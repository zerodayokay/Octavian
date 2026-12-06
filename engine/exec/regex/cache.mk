// Why: Provides a bounded arena-backed LRU cache mapping `(pattern_bytes, flags)` to compiled RegExp `Program`s.
// What: `DefaultCacheCap`, `MaxCacheCap`, `CacheCompileError`, `CachedProgram`, `ProgramCache`, `PackFlagsMask`, and `ProgramCache.{New,Len,Hits,Misses,GetOrCompile}`.
// How: Keeps zero globals and zero `unsafe`: callers own the `ProgramCache` and its backing arena, avoiding repeated pattern parses and compilation on hot `exec`/literal paths.

import oct_front.prism.regexp
import std.simd

/// Default LRU capacity of a `ProgramCache`.
export const DefaultCacheCap: int = 32

/// Maximum LRU capacity accepted by `ProgramCache.New`.
export const MaxCacheCap: int = 64

/// Combined error set returned by `ProgramCache.GetOrCompile`.
export type CacheCompileError = CompileError | regexp.RegexParseError

/// One compiled pattern entry stored inside a `ProgramCache`.
export view struct CachedProgram {
    export src: []u8
    export flags_mask: u8
    export hash: u64
    export prog: Program
    export capture_count: u32
    export named_groups: []regexp.NamedGroup
    last_used: u64
}

/// Bounded LRU cache mapping `(pattern_bytes, flags)` to compiled `Program` + capture metadata.
export view struct ProgramCache {
    a: &Arena
    entries: List[CachedProgram]
    cap: int
    clock: u64
    hits: u64
    misses: u64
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
    var h: u64 = 14695981039346656037
    for b in src {
        h = (h ^ u64(b)) *% 1099511628211
    }
    return (h ^ u64(flags_mask)) *% 1099511628211
}

/// Creates a new bounded LRU `ProgramCache` backed by `a` (`capacity` clamped to `[1, MaxCacheCap]`).
export ProgramCache.New(a: &Arena, capacity: int): ProgramCache from a {
    c := if capacity <= 0 { DefaultCacheCap } else if capacity > MaxCacheCap { MaxCacheCap } else { capacity }
    return ProgramCache(
        a: a,
        entries: List[CachedProgram].New(a),
        cap: c,
        clock: 0,
        hits: 0,
        misses: 0,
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

/// Looks up `(src, flags)` in the cache, returning its index if present.
ProgramCache.FindIndex(&self, src: []u8, flags_mask: u8, hash: u64): ?int {
    items := self.entries.Items()
    for i in 0..items.Len() {
        e := &items[i]
        if e.hash == hash && e.flags_mask == flags_mask && simd.Equal(e.src, src) {
            return some(i)
        }
    }
    return none
}

/// Copies `src` bytes into `a`.
CopyBytes(a: &Arena, src: []u8): OutOfMemory![]u8 from a {
    dst := try a.Slice[u8](src.Len())
    dst.CopyFrom(src)
    return dst[..]
}

/// Deep-copies `named` group descriptors into `a` so cached entries outlive parse scratch arenas.
CopyNamedGroups(a: &Arena, named: []regexp.NamedGroup): OutOfMemory![]regexp.NamedGroup from a {
    var dst := List[regexp.NamedGroup].New(a)
    for i in 0..named.Len() {
        nb := try CopyBytes(a, named[i].name.AsBytes())
        name_s := str.From(nb) else { "" }
        try dst.Push(regexp.NamedGroup(name: name_s, index: named[i].index))
    }
    return dst.Done()[..]
}

/// Returns the cached `CachedProgram` for `(src, flags)`, parsing and compiling via `CompileWithSource` on a miss
/// and evicting the least-recently-used entry when full.
export ProgramCache.GetOrCompile(mut self, src: []u8, flags: regexp.RegexFlags): CacheCompileError!&CachedProgram from self *self into self {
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
    var parse_sc := try self.a.Sub()
    defer parse_sc.Free()
    parsed := try regexp.ParseBytesWithFlags(&parse_sc, src, flags)
    prog := try CompileWithSource(self.a, &parsed, src)
    src_copy := try CopyBytes(self.a, src)
    named_copy := try CopyNamedGroups(self.a, parsed.named_groups)
    entry := CachedProgram(
        src: src_copy,
        flags_mask: mask,
        hash: hash,
        prog: prog,
        capture_count: parsed.capture_count,
        named_groups: named_copy,
        last_used: tick,
    )
    if self.entries.Len() < self.cap {
        idx := self.entries.Len()
        try self.entries.Push(entry)
        return &self.entries.Items()[idx]
    }
    // Evict the least-recently-used entry.
    var victim := 0
    var oldest := self.entries.Items()[0].last_used
    for i in 1..self.entries.Len() {
        if self.entries.Items()[i].last_used < oldest {
            oldest = self.entries.Items()[i].last_used
            victim = i
        }
    }
    self.entries.ItemsMut()[victim] = entry
    return &self.entries.Items()[victim]
}
