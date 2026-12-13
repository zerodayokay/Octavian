// Why: Script caching should avoid parsing without retaining discarded
// envelopes or accepting unverified instructions.
// What: The build fingerprint and memory and host bytecode stores.
// How: Key the in-memory store by full digests and keep one dense byte
// buffer. External storage receives exactly the same keys and bytes.

import oct_front.lumen
import oct_front.lumen.cache
import oct_object.realm
import std.dyn
import std.hash
import std.simd

// Compute the fingerprint once at build time. A format bump or intrinsic
// table resize also invalidates envelopes compiled without a source key.
const CacheFingerprint: cache.BuildId = BuildFingerprint(EvalArena()).Must() fuel 1_000_000

BuildFingerprint(a: &Arena): OutOfMemory!cache.BuildId {
    text := try a.Fmt("octavian-luma-{format}-{intrinsics}", (
        format: lumen.LumenFormatVersion,
        intrinsics: realm.IntrinsicCount,
    ))
    return hash.Blake3(text.AsBytes())
}

/// Returns the deterministic cache build fingerprint for this Octavian Lumen bytecode format.
export DefaultCacheBuildId(): cache.BuildId {
    return CacheFingerprint
}

/// Abstract bytecode cache store for `ScriptEvaluationWithCache` (zero `Io` below `octavian`, `CS5`).
export interface BytecodeCache {
    /// Looks up a cached portable `"LUMA"` entry for `key`, copying/borrowing bytes into `a`.
    Get(mut self, a: &Arena, key: &cache.Key): OutOfMemory!?[]u8 from a
    /// Persists a verified, sealed `"LUMA"` entry for `key`.
    Put(mut self, key: &cache.Key, entry: []u8): OutOfMemory!void
    /// Called when a returned entry failed decoding, atom remapping, or LV1-LV15 verification (SX19).
    OnCorrupt(mut self, key: &cache.Key)
}

// Keep full digest equality even when two keys share the same hash bucket.
struct CacheTag {
    bytes: cache.Key
}

impl Eq for CacheTag {
    Eq(&self, other: &CacheTag): bool {
        return simd.Equal(&self.bytes, &other.bytes)
    }
}

impl Hash for CacheTag {
    Hash(&self, h: mut Hasher) {
        h.Bytes(&self.bytes)
    }
}

struct MemCacheSlot {
    off: int
    len: int
}

/// In-memory bytecode cache implementing `BytecodeCache` for instant repeat script startup without
/// re-parsing or re-generating bytecode, with full atom remapping and LV1-LV15 verification on hit.
export view struct MemoryBytecodeCache {
    slots: Map[CacheTag, MemCacheSlot]
    blob: List[u8]
    /// Number of cache hits whose entries loaded from the cache.
    export hits: u64
    /// Number of cache misses (compiled from source).
    export misses: u64
    /// Number of verified entries stored into the cache.
    export stores: u64
    /// Number of corrupt or unverified entries evicted via `OnCorrupt`.
    export corruptions: u64
}

/// Creates an empty `MemoryBytecodeCache` backed by arena `a`.
export MemoryBytecodeCache.New(a: &Arena): MemoryBytecodeCache from a {
    return MemoryBytecodeCache(
        slots: Map[CacheTag, MemCacheSlot].New(a),
        blob: List[u8].New(a),
        hits: 0,
        misses: 0,
        stores: 0,
        corruptions: 0,
    )
}

// The blob contains only live entries. An eviction or a size-changing
// replacement is rare, so compact it here and keep lookups constant time.
MemoryBytecodeCache.RemoveBytes(mut self, slot: MemCacheSlot) {
    if slot.len == 0 {
        return
    }
    tail := slot.off + slot.len
    n := self.blob.Len() - slot.len
    bytes := self.blob.ItemsMut()
    for at in slot.off..n {
        bytes[at] = bytes[at + slot.len]
    }
    self.blob.Truncate(n)
    var it := self.slots.IterMut()
    for pair := it.Next() {
        if pair.value.off >= tail {
            pair.value.off -= slot.len
        }
    }
}

impl BytecodeCache for MemoryBytecodeCache {
    Get(mut self, a: &Arena, key: &cache.Key): OutOfMemory!?[]u8 from a {
        tag := CacheTag(bytes: *key)
        sl := self.slots.Get(&tag) else {
            self.misses += 1
            return none
        }
        dup := try a.Slice[u8](sl.len)
        (mut dup[..]).CopyFrom(self.blob.Items()[sl.off..sl.off + sl.len])
        self.hits += 1
        return some(dup[..])
    }

    Put(mut self, key: &cache.Key, entry: []u8): OutOfMemory!void {
        tag := CacheTag(bytes: *key)
        if prev := self.slots.Get(&tag) {
            slot := *prev
            if slot.len == entry.Len() {
                (mut self.blob.ItemsMut()[slot.off..slot.off + slot.len]).CopyFrom(entry)
                self.stores += 1
                return
            }
            if entry.Len() > slot.len {
                try self.blob.Reserve(entry.Len() - slot.len)
            }
            self.RemoveBytes(slot)
        } else {
            // Reserve before publishing either half of a new entry.
            try self.blob.Reserve(entry.Len())
        }
        try self.slots.Set(tag, MemCacheSlot(off: self.blob.Len(), len: entry.Len()))
        try self.blob.Extend(entry)
        self.stores += 1
    }

    OnCorrupt(mut self, key: &cache.Key) {
        self.corruptions += 1
        tag := CacheTag(bytes: *key)
        if slot := self.slots.Remove(&tag) {
            self.RemoveBytes(slot)
        }
    }
}

/// Zero-`Io`, zero-`unsafe` host disk/external bytecode cache hook table.
/// Hosts (e.g. `octavian` CLI or embedders) supply filesystem/KV backing via function pointers.
export plain view struct DiskCacheHooks {
    /// Optional type-erased host cache handle (`&HostDiskCache` in `octavian`; `none` for C ABI).
    export host: ?dyn.SharedRef
    /// Opaque host context word forwarded to every callback.
    export ctx: u64
    /// Reads cached bytes for `key` into `a`, returning `none` on miss.
    export get: ?fn(host: ?dyn.SharedRef, ctx: u64, a: &Arena, key: &cache.Key): OutOfMemory!?[]u8 from a
    /// Persists verified sealed `"LUMA"` bytes for `key`.
    export put: ?fn(?dyn.SharedRef, u64, &cache.Key, []u8): OutOfMemory!void
    /// Evicts a corrupt or rejected entry for `key` (SX19).
    export on_corrupt: ?fn(?dyn.SharedRef, u64, &cache.Key): void
}

/// Adapts `DiskCacheHooks` to the `BytecodeCache` interface.
export view struct HostBytecodeCache {
    export hooks: DiskCacheHooks
}

impl BytecodeCache for HostBytecodeCache {
    Get(mut self, a: &Arena, key: &cache.Key): OutOfMemory!?[]u8 from a {
        if f := self.hooks.get {
            return try f(self.hooks.host, self.hooks.ctx, a, key)
        }
        return none
    }

    Put(mut self, key: &cache.Key, entry: []u8): OutOfMemory!void {
        if f := self.hooks.put {
            try f(self.hooks.host, self.hooks.ctx, key, entry)
        }
    }

    OnCorrupt(mut self, key: &cache.Key) {
        if f := self.hooks.on_corrupt {
            f(self.hooks.host, self.hooks.ctx, key)
        }
    }
}
