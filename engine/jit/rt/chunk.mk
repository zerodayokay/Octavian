// Why: A cluster's 64 KiB executable chunks need fine-grained 64-byte granule allocation tracking outside executable memory.
// What: InstChunk, InstChunks, and granule bitset helpers (FirstFit, FirstFitFrom, Mark, Reserve, Add) for chunk-local placement.
// How: Maintains a 16-word (1024-bit) granule map per chunk in trusted memory, pre-reserves chunk slots before taking the code-space lock, and allocates via bit-scanning first fit without spanning chunks.

import oct_platform.vm
import std.raw

// The granule, the granules of a chunk, and the 64-bit words of a chunk's map.
const InstGranuleBytes: int = 64
const InstGranules: int = 1024
const InstGranuleWords: int = 16

// One chunk the cluster holds: the chunk (none only in a slot not yet handed one), its region's base, its granule map
// (a bit set while the granule is taken) and its free granules.
struct InstChunk {
    chunk: ?vm.Chunk
    region: u64
    used: [16]u64
    free: int
}

// A slot that holds no chunk yet: `InstChunks.Reserve` grows the list with these before the code-space lock.
InstChunk.Empty(): InstChunk {
    return InstChunk(chunk: none, region: 0, used: [0; 16], free: 0)
}

// The chunk `c` with every granule free.
InstChunk.Fresh(c: vm.Chunk): InstChunk {
    return InstChunk(chunk: some(c), region: c.RegionChunk().Base(), used: [0; 16], free: InstGranules)
}

// The first granule of the first run of `n` free granules, or -1: first fit. O(runs in the map), at most 1024 steps;
// a taken or free stretch inside a word is skipped by one count of trailing bits.
InstChunk.FirstFit(&self, n: int): int {
    return self.FirstFitFrom(n, 0)
}

InstChunk.FirstFitFrom(&self, n: int, floor: int): int {
    if n > self.free || n > InstGranules - floor {
        return -1
    }
    var g := floor
    var run := floor
    for g < InstGranules {
        b := g & 63
        w := self.used[g >> 6] >> Cast[u64](b)
        if w & 1 != 0 {
            // Taken granules from g: the trailing ones of w (at most 64 - b, since w's top b bits are zero).
            g += Cast[int](raw.Ctz64(~w))
            run = g
            continue
        }
        free := if w == 0 { 64 - b } else { Cast[int](raw.Ctz64(w)) }
        g += free
        if g - run >= n {
            return run
        }
    }
    return -1
}

// Marks granules [g, g + n) taken (`on`) or free; they lie in the map and are all in the other state.
InstChunk.Mark(mut self, g: int, n: int, on: bool) {
    var i := g
    end := g + n
    for i < end {
        b := i & 63
        k := if end - i < 64 - b { end - i } else { 64 - b }
        bits := if k == 64 { ~u64(0) } else { ((u64(1) << Cast[u64](k)) - 1) << Cast[u64](b) }
        if on {
            self.used[i >> 6] |= bits
        } else {
            self.used[i >> 6] &= ~bits
        }
        i += k
    }
    self.free += if on { -n } else { n }
}

// The cluster's chunk slots: `n` of them hold chunks, in handout order; the list's tail holds empty slots
// `Reserve` added, so taking a chunk under the code-space lock allocates nothing.
linear struct InstChunks {
    slots: HeapList[InstChunk]
    n: int
}

InstChunks.New(a: &Alloc): InstChunks from a {
    return InstChunks(slots: HeapList[InstChunk].New(a), n: 0)
}

InstChunks.Free(self, a: &Alloc) {
    InstChunks(slots, n) := self
    _ = n
    slots.Free(a)
}

// Grows the list so `more` chunks can be added without allocating.
InstChunks.Reserve(mut self, a: &Alloc, more: int): OutOfMemory!void {
    for self.slots.Len() < self.n + more {
        try self.slots.Push(a, InstChunk.Empty())
    }
}

// Adds chunk `c` in the next reserved slot and returns the slot. Precondition: `Reserve` left one.
InstChunks.Add(mut self, c: vm.Chunk): int {
    s := self.n
    self.slots[s] = InstChunk.Fresh(c)
    self.n = s + 1
    return s
}

// The first slot whose chunk has `n` free granules in a row, and the first of them; slot -1 for none.
InstChunks.FirstFit(&self, n: int, stubs: &InstStubs, guard: &vm.CodeSpaceGuard): (slot: int, g: int) {
    fresh := guard.FreshPages()
    for s in 0..self.n {
        slot := &self.slots[s]
        c := slot.chunk else {
            continue
        }
        floor := if fresh { guard.FreshFloor(c) / InstGranuleBytes } else { 0 }
        if stubs.granules > 0 && stubs.CopyIn(slot.region) == 0 {
            // A refused copy frees its granules, but a fresh-mode write can still have retired those pages.
            if slot.free == InstGranules && floor + n + stubs.granules <= InstGranules {
                return (slot: s, g: floor + stubs.granules)
            }
            continue
        }
        g := slot.FirstFitFrom(n, floor)
        if g >= 0 {
            return (slot: s, g: g)
        }
    }
    return (slot: -1, g: -1)
}
