// Why: small backing stores (1 B to 4 KiB) would waste virtual pages if allocated as individual 4 KiB runs.
// What: `SizeClassCount`, `MinClassBytes`, `MaxClassBytes`, `SlabBytes`, `SlabPages`, `ClassBytes`, `ClassFor`, `Slot`, and `Slabs` (`New`, `SlabCount`, `Take`, `Give`, `DecommitAll`).
// How: carves power-of-two aligned slots (16 B to 4 KiB) out of 64 KiB data-cage slabs and keeps free lists in Mk memory.

import cage
import oct_platform.vm

/// Number of size classes: 16, 32, ..., 4096 bytes.
export const SizeClassCount: int = 9

/// The smallest class's size in bytes.
export const MinClassBytes: u64 = 16

/// The largest class's size: larger stores are page runs (XM1).
export const MaxClassBytes: u64 = 4096

/// Bytes of one slab (16 pages).
export const SlabBytes: u64 = 65536

/// Pages of one slab.
export const SlabPages: u32 = 16

/// The size in bytes of class `k`.
export ClassBytes(k: u8): u64 {
    return MinClassBytes << u64(k)
}

/// The smallest class that holds `n` bytes, 1 <= n <= MaxClassBytes.
export ClassFor(n: u64): u8 {
    var k: u8 = 0
    for ClassBytes(k) < n && k < 8 {
        k = k +% 1
    }
    return k
}

/// The size-class slot allocator.
export view struct Slabs {
    bump: [9]u64
    end: [9]u64
    free0: List[u64]
    free1: List[u64]
    free2: List[u64]
    free3: List[u64]
    free4: List[u64]
    free5: List[u64]
    free6: List[u64]
    free7: List[u64]
    free8: List[u64]
    slab_bases: List[u64]
    slabs: u32
}

/// An allocator with no slabs yet.
export Slabs.New(a: &Arena): Slabs from a {
    return Slabs(
        bump: [0; 9],
        end: [0; 9],
        free0: List[u64].New(a),
        free1: List[u64].New(a),
        free2: List[u64].New(a),
        free3: List[u64].New(a),
        free4: List[u64].New(a),
        free5: List[u64].New(a),
        free6: List[u64].New(a),
        free7: List[u64].New(a),
        free8: List[u64].New(a),
        slab_bases: List[u64].New(a),
        slabs: 0,
    )
}

/// The number of slabs committed.
export Slabs.SlabCount(&self): u32 {
    return self.slabs
}

Slabs.FreeList(mut self, k: u8): mut List[u64] {
    if k == 0 { return mut self.free0 }
    if k == 1 { return mut self.free1 }
    if k == 2 { return mut self.free2 }
    if k == 3 { return mut self.free3 }
    if k == 4 { return mut self.free4 }
    if k == 5 { return mut self.free5 }
    if k == 6 { return mut self.free6 }
    if k == 7 { return mut self.free7 }
    return mut self.free8
}

/// A slot taken for class `k`: its data-cage offset, and whether it was used before (its bytes are then the caller's
/// to zero; a fresh slot of a fresh slab reads zero).
export struct Slot {
    export offset: u64
    export reused: bool
}

/// Takes a slot of class `k`: a freed one first, else the next of the class's slab, else a new slab from `runs`,
/// committed through `c`. Fails OutOfMemory when the data cage or the commit is exhausted.
export Slabs.Take(mut self, k: u8, runs: mut RunAlloc, c: &cage.Cage, rt: &vm.ReservationTable): vm.Error!Slot {
    if off := self.FreeList(k).Pop() {
        return Slot(offset: off, reused: true)
    }
    i := Cast[int](k)
    if self.bump[i] >= self.end[i] {
        start := runs.Take(SlabPages) else {
            fail OutOfMemory
        }
        base := u64(start) *% DataPageBytes
        c.CommitDataRange(rt, base, SlabBytes) else err {
            _ = runs.Give(start, SlabPages)
            fail err
        }
        self.slab_bases.Push(base) else err {
            c.DecommitDataRange(rt, base, SlabBytes) else {}
            _ = runs.Give(start, SlabPages)
            fail err
        }
        self.bump[i] = base
        self.end[i] = base +% SlabBytes
        self.slabs = self.slabs +% 1
    }
    off := self.bump[i]
    self.bump[i] = off +% ClassBytes(k)
    return Slot(offset: off, reused: false)
}

/// Returns the slot at `offset` to class `k`. False when its free stack cannot grow (arena exhaustion): the slot is
/// then lost, never reused, which is safe.
export Slabs.Give(mut self, k: u8, offset: u64): bool {
    self.FreeList(k).Push(offset) else {
        return false
    }
    return true
}

/// Decommits all committed 64 KiB slabs owned by this allocator back to reserved pages.
export Slabs.DecommitAll(mut self, c: &cage.Cage, rt: &vm.ReservationTable) {
    items := self.slab_bases.Items()
    for i in 0..items.Len() {
        c.DecommitDataRange(rt, items[i], SlabBytes) else {}
    }
    self.slab_bases.Clear()
    for k in 0..SizeClassCount {
        self.bump[k] = 0
        self.end[k] = 0
        self.FreeList(Trunc[u8](k)).Clear()
    }
    self.slabs = 0
}
