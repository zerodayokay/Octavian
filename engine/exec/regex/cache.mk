// Why: Provides a bounded arena-backed LRU cache mapping `(pattern_bytes, flags)` to compiled RegExp `Program`s.
// What: `DefaultCacheCap`, `MaxCacheCap`, `CacheCompileError`, `CachedProgram`, `ProgramCache`, `PackFlagsMask`, and `ProgramCache.{New,Len,Hits,Misses,GetOrCompile}`.
// How: Keeps zero globals and zero `unsafe`: callers own the `ProgramCache` and its backing arena, avoiding repeated pattern parses and compilation on hot `exec`/literal paths.

import oct_front.prism.regexp
import std.simd

/// Default LRU entry capacity of a `ProgramCache`.
export const DefaultCacheCap: int = 32

/// Maximum LRU entry capacity accepted by `ProgramCache.New` / `NewWithAlloc`.
export const MaxCacheCap: int = 64

/// Default maximum total resident bytes across all cached compiled regex programs (`512 KiB`, `[B-3]`).
export const DefaultCacheMaxBytes: u64 = 512 * 1024

/// Maximum configurable resident-byte budget accepted by `ProgramCache.NewWithAlloc` (`2 MiB`, `[B-3]`).
export const MaxCacheBytes: u64 = 2 * 1024 * 1024

/// FNV-1a 64-bit offset basis for pattern cache key hashing.
const CacheFnvOffset: u64 = 14695981039346656037

/// FNV-1a 64-bit prime for pattern cache key hashing.
const CacheFnvPrime: u64 = 1099511628211

/// Fixed per-entry accounting overhead (header structs and `HeapList` metadata) in bytes.
const CachedEntryHeaderBytes: u64 = 256

/// Combined error set returned by `ProgramCache.GetOrCompile`.
export type CacheCompileError = CompileError | regexp.RegexParseError

/// Named capture group span indexing into `CachedProgram.named_bytes`.
export struct CachedNamedGroupMeta {
    export start: int
    export len: int
    export index: u32
}

/// One compiled pattern entry owned by a `ProgramCache` (`[B-3]`).
/// Linear: all buffers live in `HeapList`s backed by `ProgramCache.alloc` and are freed immediately on eviction or `Close`.
export linear view struct CachedProgram {
    src: HeapList[u8]
    export flags_mask: u8
    export hash: u64
    engine: Engine
    flags: regexp.RegexFlags
    slots: u32
    insts: HeapList[Inst]
    sets: HeapList[Set]
    ranges: HeapList[Range]
    bytes: HeapList[u8]
    pool: HeapList[u32]
    regs: u32
    start: u32
    anchored_start: bool
    prefix: HeapList[u8]
    required: ?u8
    export capture_count: u32
    named_bytes: HeapList[u8]
    named_meta: HeapList[CachedNamedGroupMeta]
    export byte_size: u64
    last_used: u64
}

impl Free for CachedProgram {
    Free(self, a: &Alloc) {
        CachedProgram(
            src,
            flags_mask: _,
            hash: _,
            engine: _,
            flags: _,
            slots: _,
            insts,
            sets,
            ranges,
            bytes,
            pool,
            regs: _,
            start: _,
            anchored_start: _,
            prefix,
            required: _,
            capture_count: _,
            named_bytes,
            named_meta,
            byte_size: _,
            last_used: _,
        ) := self
        src.Free(a)
        insts.Free(a)
        sets.Free(a)
        ranges.Free(a)
        bytes.Free(a)
        pool.Free(a)
        prefix.Free(a)
        named_bytes.Free(a)
        named_meta.Free(a)
    }
}

/// Zero-copy `Program` view borrowing this cached entry's flat POD buffers (`[B-3]`).
export CachedProgram.AsProgram(&self): Program from self {
    return Program(
        engine: self.engine,
        flags: self.flags,
        slots: self.slots,
        insts: self.insts.Items(),
        sets: self.sets.Items(),
        ranges: self.ranges.Items(),
        bytes: self.bytes.Items(),
        pool: self.pool.Items(),
        regs: self.regs,
        start: self.start,
        analysis: Analysis(
            anchored_start: self.anchored_start,
            prefix: self.prefix.Items(),
            required: self.required,
        ),
    )
}

/// Returns the cached pattern source bytes.
export CachedProgram.SrcBytes(&self): []u8 from self {
    return self.src.Items()
}

/// Returns the number of named capture groups recorded on this cached pattern.
export CachedProgram.NamedCount(&self): int {
    return self.named_meta.Len()
}

/// Returns named capture group `i` borrowing its UTF-8 name slice from `self`.
export CachedProgram.NamedGroupAt(&self, i: int): regexp.NamedGroup from self {
    m := self.named_meta.Items()[i]
    nb := self.named_bytes.Items()[m.start..m.start + m.len]
    ns := str.From(nb) else { "" }
    return regexp.NamedGroup(name: ns, index: m.index)
}

/// Bounded LRU cache mapping `(pattern_bytes, flags)` to heap-owned compiled `CachedProgram` entries (`[B-3]`).
/// Linear: call `Close()` on teardown to release all resident entries back to `alloc`.
export linear view struct ProgramCache {
    a: &Arena
    alloc: &Alloc
    entries: HeapList[CachedProgram]
    oversized: HeapList[CachedProgram]
    cap: int
    max_bytes: u64
    resident_bytes: u64
    clock: u64
    hits: u64
    misses: u64
    evictions: u64
}

/// Packs `regexp.RegexFlags` into an 8-bit cache key mask.
export PackFlagsMask(f: regexp.RegexFlags): u8 {
    var m: u8 = 0
    if f.has_indices { m = m | 1 }
    if f.global { m = m | 2 }
    if f.ignore_case { m = m | 4 }
    if f.multiline { m = m | 8 }
    if f.dot_all { m = m | 16 }
    if f.unicode { m = m | 32 }
    if f.unicode_sets { m = m | 64 }
    if f.sticky { m = m | 128 }
    return m
}

/// FNV-1a 64-bit hash over `(src, flags_mask)`.
HashPatternKey(src: []u8, flags_mask: u8): u64 {
    var h := CacheFnvOffset
    for b in src {
        h = (h ^ u64(b)) *% CacheFnvPrime
    }
    return (h ^ u64(flags_mask)) *% CacheFnvPrime
}

/// Creates a bounded LRU `ProgramCache` backed by `a` and `a.Alloc()` (`capacity` clamped to `[1, MaxCacheCap]`).
export ProgramCache.New(a: &Arena, capacity: int): ProgramCache from a {
    return ProgramCache.NewWithAlloc(a, a.Alloc(), capacity, DefaultCacheMaxBytes)
}

/// Creates a bounded LRU `ProgramCache` compiling misses into ephemeral `a.Sub()` arenas and storing
/// cached entries in `alloc` up to `capacity` entries and `max_bytes` resident bytes (`[B-3]`).
export ProgramCache.NewWithAlloc(
    a: &Arena,
    alloc: &Alloc,
    capacity: int,
    max_bytes: u64,
): ProgramCache from a, alloc {
    c := if capacity <= 0 { DefaultCacheCap } else if capacity > MaxCacheCap { MaxCacheCap } else { capacity }
    mb := if max_bytes == 0 {
        DefaultCacheMaxBytes
    } else if max_bytes > MaxCacheBytes {
        MaxCacheBytes
    } else {
        max_bytes
    }
    return ProgramCache(
        a: a,
        alloc: alloc,
        entries: HeapList[CachedProgram].New(alloc),
        oversized: HeapList[CachedProgram].New(alloc),
        cap: c,
        max_bytes: mb,
        resident_bytes: 0,
        clock: 0,
        hits: 0,
        misses: 0,
        evictions: 0,
    )
}

/// Number of entries currently resident in the cache.
export ProgramCache.Len(&self): int {
    return self.entries.Len()
}

/// Cumulative cache hits.
export ProgramCache.Hits(&self): u64 {
    return self.hits
}

/// Cumulative cache misses.
export ProgramCache.Misses(&self): u64 {
    return self.misses
}

/// Cumulative LRU/byte-budget evictions that freed resident entries (`[B-3]`).
export ProgramCache.Evictions(&self): u64 {
    return self.evictions
}

/// Current resident bytes held across cached entries (bounded by `max_bytes`; `[B-3]`).
export ProgramCache.ResidentBytes(&self): u64 {
    return self.resident_bytes
}

/// Configured resident byte limit (`[B-3]`).
export ProgramCache.MaxBytes(&self): u64 {
    return self.max_bytes
}

ProgramCache.FreeOversized(mut self) {
    for o := self.oversized.Pop() {
        o.Free(self.alloc)
    }
}

/// Frees all cached entries while keeping the cache reusable (`[B-3]`).
export ProgramCache.Clear(mut self) {
    self.FreeOversized()
    for e := self.entries.Pop() {
        e.Free(self.alloc)
    }
    self.resident_bytes = 0
}

/// Releases all cached entries and internal storage back to `alloc` (`[B-3]`).
export ProgramCache.Close(self) {
    ProgramCache(
        a: _,
        alloc,
        entries,
        oversized,
        cap: _,
        max_bytes: _,
        resident_bytes: _,
        clock: _,
        hits: _,
        misses: _,
        evictions: _,
    ) := self
    var ov := oversized
    for o := ov.Pop() {
        o.Free(alloc)
    }
    ov.Free(alloc)
    var ent := entries
    for e := ent.Pop() {
        e.Free(alloc)
    }
    ent.Free(alloc)
}

/// Looks up `(src, flags)` in the cache, returning its index if present.
ProgramCache.FindIndex(&self, src: []u8, flags_mask: u8, hash: u64): ?int {
    items := self.entries.Items()
    for i in 0..items.Len() {
        e := &items[i]
        if e.hash == hash && e.flags_mask == flags_mask && simd.Equal(e.src.Items(), src) {
            return some(i)
        }
    }
    return none
}

CopyU8ToHeap(alloc: &Alloc, src: []u8): OutOfMemory!HeapList[u8] from alloc {
    var dst := HeapList[u8].New(alloc)
    if src.Len() > 0 {
        dst.Extend(alloc, src) else err {
            dst.Free(alloc)
            fail err
        }
    }
    return dst
}

CopyU32ToHeap(alloc: &Alloc, src: []u32): OutOfMemory!HeapList[u32] from alloc {
    var dst := HeapList[u32].New(alloc)
    if src.Len() > 0 {
        dst.Extend(alloc, src) else err {
            dst.Free(alloc)
            fail err
        }
    }
    return dst
}

CopyInstToHeap(alloc: &Alloc, src: []Inst): OutOfMemory!HeapList[Inst] from alloc {
    var dst := HeapList[Inst].New(alloc)
    if src.Len() > 0 {
        dst.Extend(alloc, src) else err {
            dst.Free(alloc)
            fail err
        }
    }
    return dst
}

CopySetToHeap(alloc: &Alloc, src: []Set): OutOfMemory!HeapList[Set] from alloc {
    var dst := HeapList[Set].New(alloc)
    if src.Len() > 0 {
        dst.Extend(alloc, src) else err {
            dst.Free(alloc)
            fail err
        }
    }
    return dst
}

CopyRangeToHeap(alloc: &Alloc, src: []Range): OutOfMemory!HeapList[Range] from alloc {
    var dst := HeapList[Range].New(alloc)
    if src.Len() > 0 {
        dst.Extend(alloc, src) else err {
            dst.Free(alloc)
            fail err
        }
    }
    return dst
}

BuildCachedEntry(
    alloc: &Alloc,
    src: []u8,
    flags_mask: u8,
    hash: u64,
    prog: &Program,
    capture_count: u32,
    named: []regexp.NamedGroup,
    tick: u64,
): OutOfMemory!CachedProgram from alloc {
    var src_h := try CopyU8ToHeap(alloc, src)
    onerr src_h.Free(alloc)
    var insts_h := try CopyInstToHeap(alloc, prog.insts)
    onerr insts_h.Free(alloc)
    var sets_h := try CopySetToHeap(alloc, prog.sets)
    onerr sets_h.Free(alloc)
    var ranges_h := try CopyRangeToHeap(alloc, prog.ranges)
    onerr ranges_h.Free(alloc)
    var bytes_h := try CopyU8ToHeap(alloc, prog.bytes)
    onerr bytes_h.Free(alloc)
    var pool_h := try CopyU32ToHeap(alloc, prog.pool)
    onerr pool_h.Free(alloc)
    var prefix_h := try CopyU8ToHeap(alloc, prog.analysis.prefix)
    onerr prefix_h.Free(alloc)
    var named_bytes := HeapList[u8].New(alloc)
    onerr named_bytes.Free(alloc)
    var named_meta := HeapList[CachedNamedGroupMeta].New(alloc)
    onerr named_meta.Free(alloc)
    for i in 0..named.Len() {
        nb := named[i].name.AsBytes()
        start := named_bytes.Len()
        if nb.Len() > 0 {
            try named_bytes.Extend(alloc, nb)
        }
        try named_meta.Push(alloc, CachedNamedGroupMeta(start: start, len: nb.Len(), index: named[i].index))
    }
    total_bytes := CachedEntryHeaderBytes +%
        Cast[u64](src.Len()) +%
        Cast[u64](prog.insts.Len()) *% Cast[u64](SizeOf[Inst]()) +%
        Cast[u64](prog.sets.Len()) *% Cast[u64](SizeOf[Set]()) +%
        Cast[u64](prog.ranges.Len()) *% Cast[u64](SizeOf[Range]()) +%
        Cast[u64](prog.bytes.Len()) +%
        Cast[u64](prog.pool.Len()) *% Cast[u64](SizeOf[u32]()) +%
        Cast[u64](prog.analysis.prefix.Len()) +%
        Cast[u64](named_bytes.Len()) +%
        Cast[u64](named_meta.Len()) *% Cast[u64](SizeOf[CachedNamedGroupMeta]())
    return CachedProgram(
        src: src_h,
        flags_mask: flags_mask,
        hash: hash,
        engine: prog.engine,
        flags: prog.flags,
        slots: prog.slots,
        insts: insts_h,
        sets: sets_h,
        ranges: ranges_h,
        bytes: bytes_h,
        pool: pool_h,
        regs: prog.regs,
        start: prog.start,
        anchored_start: prog.analysis.anchored_start,
        prefix: prefix_h,
        required: prog.analysis.required,
        capture_count: capture_count,
        named_bytes: named_bytes,
        named_meta: named_meta,
        byte_size: total_bytes,
        last_used: tick,
    )
}

ProgramCache.EvictOneLru(mut self): bool {
    if self.entries.Len() == 0 {
        return false
    }
    var victim := 0
    var oldest := self.entries.Items()[0].last_used
    for i in 1..self.entries.Len() {
        if self.entries.Items()[i].last_used < oldest {
            oldest = self.entries.Items()[i].last_used
            victim = i
        }
    }
    removed := self.entries.Remove(victim)
    if self.resident_bytes >= removed.byte_size {
        self.resident_bytes = self.resident_bytes -% removed.byte_size
    } else {
        self.resident_bytes = 0
    }
    removed.Free(self.alloc)
    self.evictions += 1
    return true
}

/// Returns the cached `CachedProgram` for `(src, flags)`, compiling misses into a short-lived sub-arena
/// and evicting/freeing LRU entries to stay strictly within both `cap` and `max_bytes` (`[B-3]`).
export ProgramCache.GetOrCompile(mut self, src: []u8, flags: regexp.RegexFlags): CacheCompileError!&CachedProgram from self {
    self.FreeOversized()
    mask := PackFlagsMask(flags)
    hash := HashPatternKey(src, mask)
    self.clock += 1
    tick := self.clock
    if idx := self.FindIndex(src, mask, hash) {
        self.hits += 1
        self.entries.ItemsMut()[idx].last_used = tick
        return &self.entries.Items()[idx]
    }
    self.misses += 1
    var compile_sc := try self.a.Sub()
    defer compile_sc.Free()
    parsed := try regexp.ParseBytesWithFlags(&compile_sc, src, flags)
    prog := try CompileWithSource(&compile_sc, &parsed, src)
    entry := try BuildCachedEntry(self.alloc, src, mask, hash, &prog, parsed.capture_count, parsed.named_groups, tick)
    ebytes := entry.byte_size
    if ebytes > self.max_bytes {
        self.oversized.Push(self.alloc, entry) else err {
            entry.Free(self.alloc)
            fail err
        }
        return &self.oversized.Items()[0]
    }
    for self.entries.Len() >= self.cap || self.resident_bytes +% ebytes > self.max_bytes {
        if !self.EvictOneLru() {
            break
        }
    }
    idx := self.entries.Len()
    self.entries.Push(self.alloc, entry) else err {
        entry.Free(self.alloc)
        fail err
    }
    self.resident_bytes = self.resident_bytes +% ebytes
    return &self.entries.Items()[idx]
}
