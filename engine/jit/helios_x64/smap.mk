// Why: builds the deduplicated GC stack-map table for Helios code objects so the
// collector can locate every live reference slot from a safepoint return PC.
// What: SmapBuild (New, Count, MapCount, Add, Finish).
// How: injects the fixed closure slot [rbp-24], sorts and deduplicates each safepoint's
// slot words via a pool hash set, and Finish sorts safepoint records by return PC.

import helios_ir
import layout
import oct_heap.stack

// A free entry of the hash set.
const SmapFree: u32 = 0xFFFF_FFFF

// The hash set's first capacity (a power of two).
const SmapFirstCap: int = 16

/// A code object's stack maps being built, in a compile's arena.
export view struct SmapBuild {
    // One per safepoint: its return-pc offset in the high 32 bits, its map's start in `pool` in the low 32 bits.
    recs: List[u64]
    // The distinct maps, each its slot count then its slot words, ascending.
    pool: List[u32]
    // Open addressing over the maps' starts in `pool`, `SmapFree` when free; at most half full.
    set: mut []u32
    nmaps: int
    // One map's words while it is canonicalized.
    scratch: List[u32]
}

// The error for a malformed table.
SmapBad(): layout.CompileError {
    return layout.CompileError.Internal()
}

/// An empty table in `a`.
export SmapBuild.New(a: &Arena): layout.CompileError!SmapBuild from a {
    var set := a.Slice[u32](SmapFirstCap) else { fail helios_ir.LimitError() }
    set.Fill(SmapFree)
    return SmapBuild(recs: List[u64].New(a), pool: List[u32].New(a), set: set, nmaps: 0, scratch: List[u32].New(a))
}

/// The number of safepoints added.
export SmapBuild.Count(&self): int {
    return self.recs.Len()
}

/// The number of distinct maps stored.
export SmapBuild.MapCount(&self): int {
    return self.nmaps
}

/// Records the safepoint whose return pc is `pc` bytes from the code object's start, with the reference slots of
/// `slots` (an allocation's stack map) and the closure slot. Fails when a slot lies outside the format's range.
export SmapBuild.Add(mut self, a: &Arena into self, pc: u32, slots: []helios_ir.MachMapSlot): layout.CompileError!void {
    self.scratch.Clear()
    closure := stack.EncodeMapSlot(i64(layout.HeliosClosure), true) else { fail SmapBad() }
    self.scratch.Push(closure) else { fail helios_ir.LimitError() }
    for s in slots {
        w := stack.EncodeMapSlot(i64(s.slot) * i64(layout.FrameWordBytes), !s.index) else { fail SmapBad() }
        self.scratch.Push(w) else { fail helios_ir.LimitError() }
    }
    self.scratch.Sort(fn(x: &u32, y: &u32): bool {
        return *x < *y
    })
    var n := 1
    for i in 1..self.scratch.Len() {
        if self.scratch[i] != self.scratch[n - 1] {
            if self.scratch[i] >> 1 == self.scratch[n - 1] >> 1 {
                // One physical root cannot be traced as both a cage index and a tagged word.
                fail SmapBad()
            }
            self.scratch[n] = self.scratch[i]
            n += 1
        }
    }
    self.scratch.Resize(n, 0) else { fail helios_ir.LimitError() }
    at := try self.Intern(a)
    self.recs.Push((u64(pc) << 32) | u64(at)) else { fail helios_ir.LimitError() }
}

// FNV-1a over a map's words.
SmapHash(words: []u32): u32 {
    var h: u32 = 0x811C_9DC5
    for w in words {
        h = (h ^ w) *% 0x0100_0193
    }
    return h
}

// True when the stored map at `at` has exactly the words `words`.
SmapBuild.Equals(&self, at: u32, words: []u32): bool {
    pool := self.pool.Items()
    if int(pool[int(at)]) != words.Len() {
        return false
    }
    for i, w in words {
        if pool[int(at) + 1 + i] != w {
            return false
        }
    }
    return true
}

// The start in `pool` of the scratch map, stored once.
SmapBuild.Intern(mut self, a: &Arena into self): layout.CompileError!u32 {
    words := self.scratch.Items()
    mask := self.set.Len() - 1
    var k := int(SmapHash(words)) & mask
    for self.set[k] != SmapFree {
        if self.Equals(self.set[k], words) {
            return self.set[k]
        }
        k = (k + 1) & mask
    }
    at := Trunc[u32](self.pool.Len())
    self.pool.Push(Trunc[u32](words.Len())) else { fail helios_ir.LimitError() }
    for w in words {
        self.pool.Push(w) else { fail helios_ir.LimitError() }
    }
    self.set[k] = at
    self.nmaps += 1
    if self.nmaps * 2 > self.set.Len() {
        try self.Grow(a)
    }
    return at
}

// Doubles the hash set and reinserts every stored map.
SmapBuild.Grow(mut self, a: &Arena into self): layout.CompileError!void {
    var set := a.Slice[u32](self.set.Len() * 2) else { fail helios_ir.LimitError() }
    set.Fill(SmapFree)
    mask := set.Len() - 1
    pool := self.pool.Items()
    var at := 0
    for at < pool.Len() {
        n := int(pool[at])
        var k := int(SmapHash(pool[at + 1..at + 1 + n])) & mask
        for set[k] != SmapFree {
            k = (k + 1) & mask
        }
        set[k] = Trunc[u32](at)
        at += 1 + n
    }
    self.set = set
}

/// The table's words in `oct_heap.stack`'s format (N, the pcs ascending, each pc's map index, the maps), in `a`.
/// Fails when two safepoints share a pc. O(n log n + words).
export SmapBuild.Finish(mut self, a: &Arena): layout.CompileError![]u32 from a {
    self.recs.Sort(fn(x: &u64, y: &u64): bool {
        return *x < *y
    })
    n := self.recs.Len()
    var words := a.Slice[u32](1 + 2 * n + self.pool.Len()) else { fail helios_ir.LimitError() }
    words[0] = Trunc[u32](n)
    base := 1 + 2 * n
    for i, r in self.recs.Items() {
        pc := Trunc[u32](r >> 32)
        if i > 0 && Trunc[u32](self.recs[i - 1] >> 32) == pc {
            fail SmapBad()
        }
        words[1 + i] = pc
        words[1 + n + i] = Trunc[u32](base) + Trunc[u32](r)
    }
    for i, w in self.pool.Items() {
        words[base + i] = w
    }
    return words[..]
}
