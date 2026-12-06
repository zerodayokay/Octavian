// Why: engine execution needs wall-clock time and local timezone offsets without leaking Io into lower engine layers.
// What: HostClock (New) and BuildClockHooks.
// How: captures Io in octavian, lazily populates a wait-free CAS-guarded timezone transition cache on first local-time query, and exposes ClockHooks.

import oct_exec.runtime
import std.atomic
import std.dyn
import std.mem
import std.time

const ClockTransCap: int = 256
const ClockTzWords: int = 16
const ClockTzCap: int = ClockTzWords * 8
// 1970-01-01T00:00:00Z.. 2036-01-01T00:00:00Z (covers standard JS epoch + DST rules).
const ClockCacheMinSec: i64 = 0
const ClockCacheMaxSec: i64 = 2_082_758_400
const ClockProbeStepSec: i64 = 15 * 86_400
const ClockScratchBytes: int = 65_536

const CacheEmpty: u32 = 0
const CacheLoading: u32 = 1
const CacheReady: u32 = 2

// Wait-free read / single-writer lazy TZ cache (no lock: CAS Empty -> Loading -> Release Ready).
view struct HostClockCache {
    zone_state: atomic.Atomic[u32]
    zone_complete: atomic.Atomic[u32]
    first_offset: atomic.Atomic[u32]
    trans_len: atomic.Atomic[u32]
    trans: []atomic.Atomic[u64]
    offs: []atomic.Atomic[u32]
    tz_state: atomic.Atomic[u32]
    tz_len: atomic.Atomic[u32]
    tz_words: []atomic.Atomic[u64]
}

NewHostClockCache(a: &Arena): OutOfMemory!HostClockCache from a {
    trans := try a.Slice[atomic.Atomic[u64]](ClockTransCap)
    offs := try a.Slice[atomic.Atomic[u32]](ClockTransCap)
    tz_words := try a.Slice[atomic.Atomic[u64]](ClockTzWords)
    return HostClockCache(
        zone_state: atomic.Atomic[u32].New(CacheEmpty),
        zone_complete: atomic.Atomic[u32].New(0),
        first_offset: atomic.Atomic[u32].New(0),
        trans_len: atomic.Atomic[u32].New(0),
        trans: trans[..],
        offs: offs[..],
        tz_state: atomic.Atomic[u32].New(CacheEmpty),
        tz_len: atomic.Atomic[u32].New(0),
        tz_words: tz_words[..],
    )
}

/// Shared host wall-clock and lock-free lazily cached local time-zone state backing `runtime.ClockHooks` in
/// `octavian` (`CS5`). Defers OS TZ probing until a script queries local offset or TZ name,
/// eliminating ~57 Windows syscalls from cold start.
export view struct HostClock {
    io: Io
    cache: ?&HostClockCache
}

/// Captures the host's `Io` and allocates a lazy lock-free per-clock TZ cache in `a` with zero OS TZ syscalls.
export HostClock.New(a: &Arena, io: Io): HostClock from a {
    c := NewHostClockCache(a) else {
        return HostClock(io: io, cache: none)
    }
    slot := a.Put(c) else {
        return HostClock(io: io, cache: none)
    }
    return HostClock(io: io, cache: some(&*slot))
}

HostClockNowEpochNs(host: ?dyn.SharedRef, ctx: u64): i64 {
    _ = ctx
    if r := host {
        hc := r.Get[HostClock]()
        return time.Wall(hc.io).UnixNanos()
    }
    return 0
}

ResolveSingleOffsetUncached(io: Io, utc_epoch_sec: i64): i32 {
    var scratch: [ClockScratchBytes]u8 = [0; ClockScratchBytes]
    var fh := mem.FixedHeap.New(mut scratch[..])
    var tmp := Arena.NewIn(fh.Alloc()) else {
        return 0
    }
    defer tmp.Free()
    zone := time.Zone.Local(&tmp, io) else { time.Zone.Utc() }
    return time.FromUnix(utc_epoch_sec, 0).In(&zone).offset_seconds
}

PopulateZoneCache(io: Io, c: &HostClockCache) {
    var scratch: [ClockScratchBytes]u8 = [0; ClockScratchBytes]
    var fh := mem.FixedHeap.New(mut scratch[..])
    var tmp := Arena.NewIn(fh.Alloc()) else {
        // relaxed; published by the release store on zone_state below
        c.zone_complete.Store(0, atomic.Relaxed)
        // relaxed; published by the release store on zone_state below
        c.trans_len.Store(0, atomic.Relaxed)
        // relaxed; published by the release store on zone_state below
        c.first_offset.Store(0, atomic.Relaxed)
        // release; pairs with the acquire in HostClockLocalOffsetSec
        c.zone_state.Store(CacheReady, atomic.Release)
        return
    }
    defer tmp.Free()
    zone := time.Zone.Local(&tmp, io) else { time.Zone.Utc() }
    first_off := time.FromUnix(ClockCacheMinSec, 0).In(&zone).offset_seconds
    // relaxed; published by the release store on zone_state below
    c.first_offset.Store(Trunc[u32](first_off), atomic.Relaxed)
    var prev_t := ClockCacheMinSec
    var prev_off := first_off
    var tlen := 0
    var complete: u32 = 1
    for prev_t < ClockCacheMaxSec {
        var next_t := prev_t + ClockProbeStepSec
        if next_t > ClockCacheMaxSec {
            next_t = ClockCacheMaxSec
        }
        next_off := time.FromUnix(next_t, 0).In(&zone).offset_seconds
        if next_off != prev_off {
            var lo := prev_t
            var hi := next_t
            for hi - lo > 1 {
                mid := lo + (hi - lo) / 2
                if time.FromUnix(mid, 0).In(&zone).offset_seconds == prev_off {
                    lo = mid
                } else {
                    hi = mid
                }
            }
            if tlen < ClockTransCap {
                // relaxed; published by the release store on zone_state below
                c.trans[tlen].Store(Trunc[u64](hi), atomic.Relaxed)
                // relaxed; published by the release store on zone_state below
                c.offs[tlen].Store(Trunc[u32](time.FromUnix(hi, 0).In(&zone).offset_seconds), atomic.Relaxed)
                tlen += 1
            } else {
                complete = 0
                break
            }
            prev_off = next_off
        }
        prev_t = next_t
    }
    // relaxed; published by the release store on zone_state below
    c.trans_len.Store(Trunc[u32](Cast[u64](tlen)), atomic.Relaxed)
    // relaxed; published by the release store on zone_state below
    c.zone_complete.Store(complete, atomic.Relaxed)
    // release; pairs with the acquire in HostClockLocalOffsetSec
    c.zone_state.Store(CacheReady, atomic.Release)
}

LookupCachedOffset(c: &HostClockCache, utc_epoch_sec: i64): i32 {
    // relaxed; read only after the acquire load of CacheReady in HostClockLocalOffsetSec
    n := Cast[int](c.trans_len.Load(atomic.Relaxed))
    if n == 0 {
        // relaxed; read only after the acquire load of CacheReady in HostClockLocalOffsetSec
        return Trunc[i32](c.first_offset.Load(atomic.Relaxed))
    }
    // relaxed; read only after the acquire load of CacheReady in HostClockLocalOffsetSec
    first_t := Trunc[i64](c.trans[0].Load(atomic.Relaxed))
    if utc_epoch_sec < first_t {
        // relaxed; read only after the acquire load of CacheReady in HostClockLocalOffsetSec
        return Trunc[i32](c.first_offset.Load(atomic.Relaxed))
    }
    var lo := 0
    var hi := n
    for hi - lo > 1 {
        mid := lo + (hi - lo) / 2
        // relaxed; read only after the acquire load of CacheReady in HostClockLocalOffsetSec
        mid_t := Trunc[i64](c.trans[mid].Load(atomic.Relaxed))
        if mid_t <= utc_epoch_sec {
            lo = mid
        } else {
            hi = mid
        }
    }
    // relaxed; read only after the acquire load of CacheReady in HostClockLocalOffsetSec
    return Trunc[i32](c.offs[lo].Load(atomic.Relaxed))
}

HostClockLocalOffsetSec(host: ?dyn.SharedRef, ctx: u64, utc_epoch_sec: i64): i32 {
    _ = ctx
    if r := host {
        hc := r.Get[HostClock]()
        if c := hc.cache {
            // acquire; pairs with the release in PopulateZoneCache
            var st := c.zone_state.Load(atomic.Acquire)
            if st == CacheEmpty {
                // acqrel; pairs with the acquire in HostClockLocalOffsetSec
                if c.zone_state.CompareExchange(CacheEmpty, CacheLoading, atomic.AcqRel, atomic.Acquire).ok {
                    PopulateZoneCache(hc.io, c)
                    st = CacheReady
                } else {
                    // acquire; pairs with the release in PopulateZoneCache
                    st = c.zone_state.Load(atomic.Acquire)
                }
            }
            if st == CacheReady {
                // relaxed; read only after the acquire load of CacheReady above
                if c.zone_complete.Load(atomic.Relaxed) != 0 && utc_epoch_sec >= ClockCacheMinSec && utc_epoch_sec <= ClockCacheMaxSec {
                    return LookupCachedOffset(c, utc_epoch_sec)
                }
            }
        }
        return ResolveSingleOffsetUncached(hc.io, utc_epoch_sec)
    }
    return 0
}

ResolveTzNameUncached(io: Io, dst: mut []u8): int {
    var scratch: [16_384]u8 = [0; 16_384]
    var fh := mem.FixedHeap.New(mut scratch[..])
    var tmp := Arena.NewIn(fh.Alloc()) else {
        utc := b"UTC"
        n := if utc.Len() < dst.Len() { utc.Len() } else { dst.Len() }
        for i in 0..n {
            dst[i] = utc[i]
        }
        return n
    }
    defer tmp.Free()
    tz_id := time.LocalName(&tmp, io) else { "UTC" }
    src := tz_id.AsBytes()
    n := if src.Len() < dst.Len() { src.Len() } else { dst.Len() }
    for i in 0..n {
        dst[i] = src[i]
    }
    return n
}

PopulateTzNameCache(io: Io, c: &HostClockCache) {
    var buf: [ClockTzCap]u8 = [0; ClockTzCap]
    n := ResolveTzNameUncached(io, mut buf[..])
    for w in 0..ClockTzWords {
        var acc: u64 = 0
        for b in 0..8 {
            acc = acc | (u64(buf[w * 8 + b]) << Trunc[u32](b * 8))
        }
        // relaxed; published by the release store on tz_state below
        c.tz_words[w].Store(acc, atomic.Relaxed)
    }
    // relaxed; published by the release store on tz_state below
    c.tz_len.Store(Trunc[u32](Cast[u64](n)), atomic.Relaxed)
    // release; pairs with the acquire in HostClockLocalTzId
    c.tz_state.Store(CacheReady, atomic.Release)
}

ReadCachedTzId(c: &HostClockCache, dst: mut []u8): int {
    // relaxed; read only after the acquire load of CacheReady in HostClockLocalTzId
    cached := Cast[int](c.tz_len.Load(atomic.Relaxed))
    n := if cached < dst.Len() { cached } else { dst.Len() }
    for i in 0..n {
        // relaxed; read only after the acquire load of CacheReady in HostClockLocalTzId
        w := c.tz_words[i / 8].Load(atomic.Relaxed)
        dst[i] = Trunc[u8]((w >> Trunc[u32]((i % 8) * 8)) & 0xFF)
    }
    return n
}

HostClockLocalTzId(host: ?dyn.SharedRef, ctx: u64, dst: mut []u8): int {
    _ = ctx
    if r := host {
        hc := r.Get[HostClock]()
        if c := hc.cache {
            // acquire; pairs with the release in PopulateTzNameCache
            var st := c.tz_state.Load(atomic.Acquire)
            if st == CacheEmpty {
                // acqrel; pairs with the acquire in HostClockLocalTzId
                if c.tz_state.CompareExchange(CacheEmpty, CacheLoading, atomic.AcqRel, atomic.Acquire).ok {
                    PopulateTzNameCache(hc.io, c)
                    st = CacheReady
                } else {
                    // acquire; pairs with the release in PopulateTzNameCache
                    st = c.tz_state.Load(atomic.Acquire)
                }
            }
            if st == CacheReady {
                return ReadCachedTzId(c, dst)
            }
        }
        return ResolveTzNameUncached(hc.io, dst)
    }
    return 0
}

/// Builds a `runtime.ClockHooks` table backed by `hc` (wall-clock + local TZ with zero `Io` in `oct_exec`).
export BuildClockHooks(hc: &HostClock): runtime.ClockHooks from hc {
    return runtime.ClockHooks(
        host: some(dyn.SharedRef.Of(hc)),
        ctx: 0,
        now_epoch_ns: some(HostClockNowEpochNs),
        local_offset_sec: some(HostClockLocalOffsetSec),
        local_tz_id: some(HostClockLocalTzId),
    )
}
