// Why: object and element mutators need a unified heap facade for allocation, checked field access, write barriers, and safepoint rooting.
// What: WordRoot, PushWordRoot, and ObjectHeap with New, Alloc, PrototypeHeader, PinAsPrototype, checked Load/Store/Init helpers, SatbLogValue, and shape/kind accessors.
// How: routes small/medium allocations to an attached nursery before spilling to old/large space, enforces write barriers on mutable reference stores, and tracks raw Value words across mutator calls via WordRoot.

import oct_base.hash
import oct_heap.barrier
import oct_heap.cage
import oct_heap.cx
import oct_heap.halo
import oct_heap.trusted
import oct_heap.word
import oct_platform.vm
import std.build
import stdrt = std.runtime

/// Linear GC root guard for a raw `word.Value` held across an `ObjectHeap` call.
/// Pushes onto `ObjectHeap.root_scope` when attached, with a zero-overhead fallback for standalone unit fixtures.
export linear mut view struct WordRoot {
    root: ?stdrt.Root[word.Value]
    fallback: word.Value
}

/// Pushes a reference onto `rs` when present, returning a linear `WordRoot` that keeps `v` rooted until `Pop()`.
export PushWordRoot(rs: ?&stdrt.RootScope, v: word.Value): WordRoot from rs {
    if !word.IsReference(v) { return WordRoot(root: none, fallback: v) }
    if s := rs {
        return WordRoot(root: some(s.Push(v)), fallback: v)
    }
    return WordRoot(root: none, fallback: v)
}

/// Reads the current (possibly GC-relocated) word held by this root.
export WordRoot.Get(&self): word.Value {
    if r := &self.root {
        return r.Get()
    }
    return self.fallback
}

/// Releases the shadow-stack root slot when present.
export WordRoot.Pop(self) {
    WordRoot(root: opt, fallback: _) := self
    if r := opt {
        r.Pop()
    }
}

/// The agent's mutator view of its heap, as the object layer uses it: the cage and block table its cells are read and
/// written through, the barrier every store of a reference passes, the allocators its stores come
/// from, and the cluster secret HS2's integer keys are mixed with. One per agent; it lives as long as the caller's
/// borrow of the pieces owned by the agent.
export view struct ObjectHeap {
    c: &cage.Cage
    tbl: &vm.ReservationTable
    pool: &trusted.TrustedPool
    bt: mut trusted.BlockTable
    chunks: mut halo.ChunkPool
    old: mut halo.OldAllocator
    /// The agent's nursery (NU1). Attached small and medium allocations may use its request path (AL3).
    nursery: mut halo.Nursery
    large: mut halo.LargeAllocator
    bctx: mut barrier.BarrierContext
    agent_cx: mut cx.Cx
    hash_key: hash.Secret
    /// Optional shadow-stack root scope copied by value to root words across mutator calls.
    export root_scope: ?&stdrt.RootScope
}

/// Builds the view over an agent's heap pieces and its cluster's secret (HS1, HS2).
export ObjectHeap.New(
    c: &cage.Cage,
    tbl: &vm.ReservationTable,
    pool: &trusted.TrustedPool,
    bt: mut trusted.BlockTable,
    chunks: mut halo.ChunkPool,
    old: mut halo.OldAllocator,
    nursery: mut halo.Nursery,
    large: mut halo.LargeAllocator,
    bctx: mut barrier.BarrierContext,
    agent_cx: mut cx.Cx,
    secret: hash.Secret,
): ObjectHeap from c, tbl, pool, bt, chunks, old, nursery, large, bctx, agent_cx {
    return ObjectHeap(
        c: c,
        tbl: tbl,
        pool: pool,
        bt: bt,
        chunks: chunks,
        old: old,
        nursery: nursery,
        large: large,
        bctx: bctx,
        agent_cx: agent_cx,
        hash_key: secret,
        root_scope: none,
    )
}

/// Returns the cluster secret (HS1, HS2).
export ObjectHeap.Secret(&self): hash.Secret {
    return self.hash_key
}

/// Returns the agent's context, whose `stress` word checking builds set.
export ObjectHeap.Cx(&self): &cx.Cx from self {
    return &*self.agent_cx
}

/// Returns the agent's context for writes (tests set its stress word and barrier state).
export ObjectHeap.CxMut(mut self): mut cx.Cx from self {
    return mut *self.agent_cx
}

/// Returns the cage the heap's cells live in.
export ObjectHeap.Cage(&self): &cage.Cage from self {
    return self.c
}

/// Returns the block table that guards every cell access (HV4).
export ObjectHeap.Blocks(&self): &trusted.BlockTable from self {
    return &*self.bt
}

/// Allocates a cell with word 0 `(layout, aux8)` (AL1). Small and medium cells go to an attached nursery unless its
/// overflow cap sends them to old space (AL3, AL4). Large cells use AL6. The caller initializes the remaining fields
/// before the next safepoint. Allocation may request a collection but never runs one.
export ObjectHeap.Alloc(mut self, size_bytes: u64, layout: u32, aux8: u8): vm.Error!u32 {
    class := halo.ClassifySize(size_bytes)
    if class == halo.SizeClass.Invalid || halo.Flagged(&*self.agent_cx) {
        fail OutOfMemory
    }
    if class == halo.SizeClass.Large {
        return self.large.AllocLarge(self.c, self.tbl, self.pool, mut *self.bt, mut *self.chunks, &*self.agent_cx, size_bytes, layout, aux8, false, none) else {
            if self.chunks.OomTriggered() {
                self.agent_cx.flags = self.agent_cx.flags | cx.FlagIntegrity
            }
            fail OutOfMemory
        }
    }
    // An unattached nursery can still have a string allocation cursor. Keep objects old before realm attachment.
    if !self.nursery.Attached() {
        return try self.AllocPretenured(size_bytes, layout, aux8)
    }
    idx := halo.BumpAlloc(mut *self.agent_cx, size_bytes) else {
        got := self.nursery.Request(self.c, self.tbl, self.pool, mut *self.bt, mut *self.chunks, mut *self.agent_cx, size_bytes, true) else {
            if self.chunks.OomTriggered() {
                self.agent_cx.flags = self.agent_cx.flags | cx.FlagIntegrity
            }
            fail OutOfMemory
        }
        young := got else {
            return try self.AllocPretenured(size_bytes, layout, aux8)
        }
        young
    }
    gc := barrier.BarrierBitsAtAlloc(self.agent_cx.stress)
    if !self.nursery.InitPlacement(self.c, &*self.bt, idx, size_bytes, layout, aux8, gc, 0) {
        self.agent_cx.flags = self.agent_cx.flags | cx.FlagIntegrity
        fail OutOfMemory
    }
    return idx
}

/// AL4's small and medium old-space allocation, with the initializing barrier bit and allocation-black marks.
ObjectHeap.AllocPretenured(mut self, size_bytes: u64, layout: u32, aux8: u8): vm.Error!u32 {
    return self.old.AllocPretenured(self.c, self.tbl, self.pool, mut *self.bt, mut *self.chunks, &*self.agent_cx, size_bytes, layout, aux8, none) else {
        if self.chunks.OomTriggered() {
            self.agent_cx.flags = self.agent_cx.flags | cx.FlagIntegrity
        }
        fail OutOfMemory
    }
}

/// The checked header of an object eligible to be named by a shape (HV4, S12).
export ObjectHeap.PrototypeHeader(&self, idx: u32): ?(gc: u8, shape_id: u32) {
    b := idx >> 12
    state := self.bt.LoadState(b)
    if state == trusted.BlockStateNursery {
        bounds := self.nursery.Bounds(&*self.bt, &*self.agent_cx, idx)
        if cage.CheckHv4(bounds, idx, cage.OffShapeId, 4, cage.ObjectHeaderBytes) != cage.Hv4Status.Ok {
            return none
        }
    }
    r := self.bt.ReadCell(self.c, idx, cage.ObjectHeaderBytes) else {
        return none
    }
    sid := r.U32(cage.OffShapeId)
    gc := r.U8(cage.OffGc)
    if sid < trusted.FirstDynamicShapeId || (gc & cage.GcForwarded) != 0 {
        return none
    }
    if state == trusted.BlockStatePublic || state == trusted.BlockStateImage || (gc & cage.GcPublic) != 0 {
        return some((gc: gc | cage.GcPublic, shape_id: sid))
    }
    if self.bt.GetDesc(b).owner != self.agent_cx.agent_id {
        return none
    }
    return some((gc: gc, shape_id: sid))
}

/// Pins a private object before its index is put in a shape or shape key.
/// Public/image objects and previously pinned objects already have stable indexes.
export ObjectHeap.PinAsPrototype(mut self, idx: u32): bool {
    hdr := self.PrototypeHeader(idx) else {
        return false
    }
    if (hdr.gc & (cage.GcPublic | cage.GcPinned)) == 0 {
        _ = self.bt.CellFetchOrGc(self.c, idx, cage.ObjectHeaderBytes, cage.GcPinned)
        _ = self.bt.IncPinned(idx >> 12)
    }
    return true
}

/// Reads the value word at `off` of cell `idx` of `size` bytes (V5).
export ObjectHeap.LoadValue(&self, idx: u32, size: u64, off: u64): word.Value {
    return self.bt.CellLoadValue(self.c, idx, size, off)
}

/// Reads the 4-byte field at `off >= 8` of cell `idx` (a `ref32` or a raw 32-bit field).
export ObjectHeap.LoadU32(&self, idx: u32, size: u64, off: u64): u32 {
    return self.bt.CellLoadRef32(self.c, idx, size, off)
}

/// Stores value word `v` at `off` of cell `idx` through the write barrier.
export ObjectHeap.StoreValue(mut self, idx: u32, size: u64, off: u64, v: word.Value): bool {
    return barrier.WriteBarrierValue(self.c, mut *self.bt, mut *self.bctx, mut *self.agent_cx, idx, size, off, v)
}

/// Stores `ref32` field `r` at `off` of cell `idx` through the `ref32` write barrier.
export ObjectHeap.StoreRef32(mut self, idx: u32, size: u64, off: u64, r: u32): bool {
    return barrier.WriteBarrierRef32(self.c, mut *self.bt, mut *self.bctx, mut *self.agent_cx, idx, size, off, r)
}

/// Records reference `v` in the active SATB buffer when marking is running (weak-read barrier; BR1, WK3).
export ObjectHeap.SatbLogValue(mut self, v: word.Value) {
    barrier.SatbLogValue(self.c, mut *self.bt, mut *self.bctx, mut *self.agent_cx, v)
}

/// Initializes value word `v` at `off` of a cell allocated since the last safepoint (BR4: the generational test only).
export ObjectHeap.InitValue(mut self, idx: u32, size: u64, off: u64, v: word.Value): bool {
    if !word.IsReference(v) || halo.IndexInNursery(&*self.bt, idx) {
        return self.bt.CellInitValue(self.c, idx, size, off, v)
    }
    return barrier.InitOldValueBarrier(self.c, mut *self.bt, mut *self.bctx, mut *self.agent_cx, idx, size, off, v)
}

/// Initializes `ref32` field `r` at `off` of a cell allocated since the last safepoint.
export ObjectHeap.InitRef32(mut self, idx: u32, size: u64, off: u64, r: u32): bool {
    if r == 0 || halo.IndexInNursery(&*self.bt, idx) {
        return self.bt.CellStoreRef32(self.c, idx, size, off, r)
    }
    return barrier.InitOldRef32Barrier(self.c, mut *self.bt, mut *self.bctx, mut *self.agent_cx, idx, size, off, r)
}

/// Stores a raw 8-byte word at `off >= 16` (an untraced field: no barrier, BR4).
export ObjectHeap.StoreRaw64(&self, idx: u32, size: u64, off: u64, w: u64): bool {
    return self.bt.CellStoreValue(self.c, idx, size, off, w)
}

/// Stores a raw 4-byte field at `off >= 8` (untraced: no barrier, BR4).
export ObjectHeap.StoreRaw32(&self, idx: u32, size: u64, off: u64, w: u32): bool {
    return self.bt.CellStoreRef32(self.c, idx, size, off, w)
}

/// Reads cell `idx`'s shape id (word 0, O2).
export ObjectHeap.ShapeId(&self, idx: u32): u32 {
    return self.bt.CellLoadShapeId(self.c, idx, cage.ObjectHeaderBytes)
}

/// Publishes a new shape id on object `idx` (O2: a 4-byte release store).
export ObjectHeap.SetShapeId(&self, idx: u32, shape_id: u32): bool {
    return self.bt.CellStoreShapeId(self.c, idx, cage.ObjectHeaderBytes, shape_id)
}

/// Reads object `idx`'s elements kind byte (O2, O4) after HV4's check.
export ObjectHeap.Kind(&self, idx: u32): u8 {
    return self.bt.CellLoadAux8(self.c, idx, cage.ObjectHeaderBytes) & cage.KindMask
}

/// Writes object `idx`'s elements kind byte at its own width (O2: a 1-byte store; O4) after HV4's check.
export ObjectHeap.SetKind(&self, idx: u32, kind: u8): bool {
    return self.bt.CellStoreAux8(self.c, idx, cage.ObjectHeaderBytes, kind & cage.KindMask)
}

/// The first `size` bytes of cell `idx` after one HV4 check, for an operation that reads several of their fields (an
/// object's kind byte and elements index, a store's E3 header; O4): one check where each `LoadU32` makes its own. The
/// reader is valid until the operation's next safepoint, since only a collection frees or decommits the block. When
/// HV4 refuses the cell, `trusted.NoCellReader`, whose loads read 0, after the assertion the field accessors make in
/// non-Release builds.
ObjectHeap.ReadCell(&self, idx: u32, size: u64): trusted.CellReader {
    return self.bt.ReadCell(self.c, idx, size) else {
        if build.Profile != build.ProfileKind.Release {
            // INVARIANT HV4: the object layer reads only live cells it names, as `BlockCellFieldAddr` asserts.
            Assert(false)
        }
        return trusted.NoCellReader
    }
}
