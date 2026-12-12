// Inline the bounded integer index used by ordered Map and Set tables.
// Arguments are already staged. Nothing is written until every guard has
// succeeded. On a miss the usual call sees exactly its original arguments.

import helios
import layout
import oct_heap.cage
import masm_x64
import oct_base.coll
import oct_exec.builtins.collections
import oct_heap.barrier
import oct_heap.word
import oct_object.cell

// Keep the high half of a tagged stack word separate from its payload.
const IndexTagOff: i32 = 4

// This and the surrounding call may use only volatile registers on both ABIs.
IndexBrand(e: mut masm_x64.Enc, obj: masm_x64.Gpr, fail_to: masm_x64.Label) {
    tmp := masm_x64.Gpr.Rdx
    w32 := masm_x64.Width.W32
    w64 := masm_x64.Width.W64
    e.TestRR(w32, obj, obj)
    e.JccRelax(masm_x64.Cond.E, fail_to)
    e.MovRM(w32, tmp, masm_x64.Mem.Indexed(masm_x64.Gpr.R14, obj, masm_x64.Scale.S8, Trunc[i32](layout.ObjShapeId)))
    e.AluRI(masm_x64.AluOp.And, w32, tmp, HeliosShapeIndexMask)
    e.ShiftRI(masm_x64.ShiftOp.Shl, w64, tmp, HeliosShapeSlotShift)
    e.MovzxRM(w32, tmp, masm_x64.Width.W16, masm_x64.Mem.Indexed(masm_x64.Gpr.R10, tmp, masm_x64.Scale.S1, HeliosShapeInstTypeDisp))
}

// Unsigned index < limit. Keep the address dependency even when the
// processor predicts a successful guard on an out-of-range input.
IndexBelow(e: mut masm_x64.Enc, index: masm_x64.Gpr, limit: masm_x64.Gpr, fail_to: masm_x64.Label) {
    tmp := masm_x64.Gpr.R11
    w := masm_x64.Width.W32
    e.AluRR(masm_x64.AluOp.Cmp, w, index, limit)
    e.JccRelax(masm_x64.Cond.Ae, fail_to)
    e.AluRR(masm_x64.AluOp.Sbb, w, tmp, tmp)
    e.AluRR(masm_x64.AluOp.And, w, index, tmp)
}

PipeIndexWrite(
    e: mut masm_x64.Enc, base: masm_x64.Gpr, off: i32, target: u32, is_map: bool, done: masm_x64.Label,
) {
    t := collections.OrderedLayout(is_map)
    slow := e.NewLabel()
    append := e.NewLabel()
    success := e.NewLabel()
    w32 := masm_x64.Width.W32
    w64 := masm_x64.Width.W64
    size := i32(layout.FrameWordBytes)
    receiver := masm_x64.Mem.Plus(base, off + size)
    key_off := off + 2 * size
    val_off := key_off + size
    seq_off := (t.stride - 1) * size
    meta_off := seq_off - size
    key := masm_x64.Mem.Plus(base, key_off)
    val := masm_x64.Mem.Plus(base, val_off)
    rax := masm_x64.Gpr.Rax
    rcx := masm_x64.Gpr.Rcx
    rdx := masm_x64.Gpr.Rdx
    r8 := masm_x64.Gpr.R8
    r9 := masm_x64.Gpr.R9
    r10 := masm_x64.Gpr.R10
    r11 := masm_x64.Gpr.R11
    r15 := masm_x64.Gpr.R15
    e.AluMI(masm_x64.AluOp.Cmp, w32, masm_x64.Mem.Plus(base, key_off + IndexTagOff), Trunc[i32](word.HiInt32))
    e.JccRelax(masm_x64.Cond.Ne, slow)
    if is_map {
        e.AluMI(masm_x64.AluOp.Cmp, w32, masm_x64.Mem.Plus(base, val_off + IndexTagOff), Trunc[i32](word.HiInt32))
        e.JccRelax(masm_x64.Cond.Ne, slow)
    }
    e.AluMI(masm_x64.AluOp.Cmp, masm_x64.Width.W8, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxBarrierState)), Trunc[i32](barrier.BarrierStateIdle))
    e.JccRelax(masm_x64.Cond.Ne, slow)
    e.TestMI(w32, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxStress)), Trunc[i32](barrier.StressBarrierSlow))
    e.JccRelax(masm_x64.Cond.Ne, slow)

    IndexMethod(e, base, off, target, if is_map { cell.InstanceMap } else { cell.InstanceSet }, slow)
    IndexTable(e, is_map, slow)
    e.MovRM(w32, r9, masm_x64.Mem.Plus(rax, t.used))
    e.AluRR(masm_x64.AluOp.Cmp, w32, r9, r8)
    e.JccRelax(masm_x64.Cond.A, slow)
    e.MovRM(w32, rcx, key)
    e.Lea(w32, rdx, masm_x64.Mem.Indexed(r8, r8, masm_x64.Scale.S1, IselNoDisp))
    IndexBelow(e, rcx, rdx, slow)
    e.Lea(w64, r10, masm_x64.Mem.Indexed(rax, rcx, masm_x64.Scale.S8, t.buckets))
    e.Lea(w64, rdx, masm_x64.Mem.Indexed(rax, rdx, masm_x64.Scale.S8, t.buckets))
    e.MovRM(w32, rcx, masm_x64.Mem.At(r10))
    e.AluRI(masm_x64.AluOp.Cmp, w32, rcx, Trunc[i32](coll.EmptyBucket))
    e.JccRelax(masm_x64.Cond.E, append)
    IndexBelow(e, rcx, r9, slow)
    if is_map {
        e.ImulRRI(w32, rcx, rcx, t.stride)
        e.MovRM(w64, r11, val)
        e.MovMR(w64, masm_x64.Mem.Indexed(rdx, rcx, masm_x64.Scale.S8, size), r11)
    }
    e.JmpRelax(success)

    // An unused slot has no references. The interpreter keeps the same
    // insertion order and sequence counter, including across clear().
    e.Bind(append)
    IndexBelow(e, r9, r8, slow)
    e.MovRM(w64, rcx, masm_x64.Mem.Plus(rax, t.seq))
    e.AluRI(masm_x64.AluOp.Add, w64, rcx, 1)
    e.MovRR(w64, r11, rcx)
    e.ShiftRI(masm_x64.ShiftOp.Shr, w64, r11, t.seq_bits)
    e.JccRelax(masm_x64.Cond.Ne, slow)
    e.ImulRRI(w32, r11, r9, t.stride)
    e.Lea(w64, rdx, masm_x64.Mem.Indexed(rdx, r11, masm_x64.Scale.S8, IselNoDisp))
    e.MovRM(w64, r11, key)
    e.MovMR(w64, masm_x64.Mem.At(rdx), r11)
    if is_map {
        e.MovRM(w64, r11, val)
        e.MovMR(w64, masm_x64.Mem.Plus(rdx, size), r11)
    }
    e.MovImm64(r11, t.live_bit)
    e.MovMR(w64, masm_x64.Mem.Plus(rdx, meta_off), r11)
    e.MovMR(w64, masm_x64.Mem.Plus(rdx, seq_off), rcx)
    e.MovMR(w64, masm_x64.Mem.Plus(rax, t.seq), rcx)
    e.MovMR(w64, masm_x64.Mem.At(r10), r9)
    e.AluRI(masm_x64.AluOp.Add, w32, r9, 1)
    e.MovMR(w64, masm_x64.Mem.Plus(rax, t.live), r9)
    e.ShiftRI(masm_x64.ShiftOp.Shl, w64, r8, 32)
    e.AluRR(masm_x64.AluOp.Or, w64, r8, r9)
    e.MovMR(w64, masm_x64.Mem.Plus(rax, t.used), r8)
    e.Bind(success)
    e.MovRM(w64, rax, receiver)
    e.JmpRelax(done)
    e.Bind(slow)
}

IndexMethod(
    e: mut masm_x64.Enc, base: masm_x64.Gpr, off: i32, target: u32, brand: u16, slow: masm_x64.Label,
) {
    w32 := masm_x64.Width.W32
    w64 := masm_x64.Width.W64
    size := i32(layout.FrameWordBytes)
    callee := masm_x64.Mem.Plus(base, off)
    receiver := masm_x64.Mem.Plus(base, off + size)
    rcx := masm_x64.Gpr.Rcx
    rdx := masm_x64.Gpr.Rdx
    r10 := masm_x64.Gpr.R10
    r14 := masm_x64.Gpr.R14
    r15 := masm_x64.Gpr.R15
    e.AluMI(masm_x64.AluOp.Cmp, w32, masm_x64.Mem.Plus(base, off + IndexTagOff), Trunc[i32](word.HiObject))
    e.JccRelax(masm_x64.Cond.Ne, slow)
    e.AluMI(masm_x64.AluOp.Cmp, w32, masm_x64.Mem.Plus(base, off + size + IndexTagOff), Trunc[i32](word.HiObject))
    e.JccRelax(masm_x64.Cond.Ne, slow)
    e.AluMI(masm_x64.AluOp.Cmp, w32, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxInterrupt)), 0)
    e.JccRelax(masm_x64.Cond.Ne, slow)
    // Verify the actual builtin and receiver. A prototype method load is
    // only a hint. Replaced, borrowed and bound methods remain ordinary calls.
    e.MovRM(w64, r10, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxShapeTable)))
    e.TestRR(w64, r10, r10)
    e.JccRelax(masm_x64.Cond.E, slow)
    e.MovRM(w32, rcx, callee)
    IndexBrand(e, rcx, slow)
    e.AluRI(masm_x64.AluOp.Sub, w32, rdx, HeliosInstanceFunction)
    e.AluRI(masm_x64.AluOp.Cmp, w32, rdx, HeliosCallableDirectRange)
    e.JccRelax(masm_x64.Cond.A, slow)
    e.AluMI(masm_x64.AluOp.Cmp, w32, masm_x64.Mem.Indexed(r14, rcx, masm_x64.Scale.S8, Trunc[i32](layout.ClosureFunctionIndex)), Trunc[i32](target))
    e.JccRelax(masm_x64.Cond.Ne, slow)
    e.MovRM(w32, rcx, receiver)
    IndexBrand(e, rcx, slow)
    e.AluRI(masm_x64.AluOp.Cmp, w32, rdx, Trunc[i32](brand))
    e.JccRelax(masm_x64.Cond.Ne, slow)
    if brand == cell.InstanceMap || brand == cell.InstanceSet {
        t := collections.OrderedLayout(brand == cell.InstanceMap)
        e.AluMI(masm_x64.AluOp.Cmp, w32, masm_x64.Mem.Indexed(r14, rcx, masm_x64.Scale.S8, t.tag), t.brand)
        e.JccRelax(masm_x64.Cond.Ne, slow)
    }
}

IndexTable(e: mut masm_x64.Enc, is_map: bool, slow: masm_x64.Label) {
    t := collections.OrderedLayout(is_map)
    w32 := masm_x64.Width.W32
    w64 := masm_x64.Width.W64
    rax := masm_x64.Gpr.Rax
    rcx := masm_x64.Gpr.Rcx
    rdx := masm_x64.Gpr.Rdx
    r8 := masm_x64.Gpr.R8
    r14 := masm_x64.Gpr.R14
    e.MovRM(w32, rax, masm_x64.Mem.Indexed(r14, rcx, masm_x64.Scale.S8, t.table))
    e.TestRR(w32, rax, rax)
    e.JccRelax(masm_x64.Cond.E, slow)
    e.Lea(w64, rax, masm_x64.Mem.Indexed(r14, rax, masm_x64.Scale.S8, IselNoDisp))
    e.AluMI(masm_x64.AluOp.Cmp, w32, masm_x64.Mem.Plus(rax, Trunc[i32](layout.ObjShapeId)), Trunc[i32](cell.InternalShapeOverflowStore))
    e.JccRelax(masm_x64.Cond.Ne, slow)

    // RAX is the table, R8 the direct capacity, R9 the used count.
    // A zero capacity denotes the ordinary keyed hash representation.
    e.MovRM(w32, r8, masm_x64.Mem.Plus(rax, t.used + IndexTagOff))
    e.AluRI(masm_x64.AluOp.Cmp, w32, r8, t.cap)
    e.JccRelax(masm_x64.Cond.A, slow)
    e.ImulRRI(w32, rdx, r8, t.stride + 2)
    e.AluRI(masm_x64.AluOp.Add, w32, rdx, t.header)
    e.AluRM(masm_x64.AluOp.Cmp, w32, rdx, masm_x64.Mem.Plus(rax, Trunc[i32](cell.OffOverflowCap)))
    e.JccRelax(masm_x64.Cond.Ne, slow)
}

// A missing identity hash proves a private object has never been
// inserted. No weak reference, allocation or property lookup is needed.
// Integer keys may also use a direct table, with the same layout as writes.
PipeIndexRead(e: mut masm_x64.Enc, target: u32, kind: u32, done: masm_x64.Label) {
    weak := kind == helios.HintWeakSet || kind == helios.HintWeakMap
    get := kind == helios.HintMapGet
    is_map := kind == helios.HintMapHas || get
    brand := if weak {
        if kind == helios.HintWeakSet { cell.InstanceWeakSet } else { cell.InstanceWeakMap }
    } else if is_map { cell.InstanceMap } else { cell.InstanceSet }
    slow := e.NewLabel()
    miss := e.NewLabel()
    t := collections.OrderedLayout(is_map)
    base := masm_x64.Gpr.Rsp
    off := Trunc[i32](PipeAuxTmp0Off)
    w32 := masm_x64.Width.W32
    w64 := masm_x64.Width.W64
    rax := masm_x64.Gpr.Rax
    rcx := masm_x64.Gpr.Rcx
    rdx := masm_x64.Gpr.Rdx
    r8 := masm_x64.Gpr.R8
    r9 := masm_x64.Gpr.R9
    key := PipeRspMem(PipeAuxTmp2Off)
    tag := PipeRspMem(PipeAuxTmp2Off + int(IndexTagOff))
    IndexMethod(e, base, off, target, brand, slow)
    // The receiver index remains in ECX.
    e.MovRM(w32, rax, key)
    if !weak {
        integer := e.NewLabel()
        e.AluMI(masm_x64.AluOp.Cmp, w32, tag, Trunc[i32](word.HiInt32))
        e.JccRelax(masm_x64.Cond.E, integer)
        IndexObjectMiss(e, tag, slow)
        e.JmpRelax(miss)
        e.Bind(integer)
        IndexTable(e, is_map, slow)
        // IndexTable leaves the table pointer in RAX and the direct
        // capacity in R8. Mask both the bucket and the resulting entry.
        e.MovRM(w32, rcx, key)
        e.Lea(w32, rdx, masm_x64.Mem.Indexed(r8, r8, masm_x64.Scale.S1, IselNoDisp))
        IndexBelow(e, rcx, rdx, slow)
        e.MovRM(w32, r9, masm_x64.Mem.Indexed(rax, rcx, masm_x64.Scale.S8, t.buckets))
        e.AluRI(masm_x64.AluOp.Cmp, w32, r9, Trunc[i32](coll.EmptyBucket))
        e.JccRelax(masm_x64.Cond.E, miss)
        IndexBelow(e, r9, r8, slow)
        if get {
            e.ImulRRI(w32, r9, r9, t.stride)
            e.AluRR(masm_x64.AluOp.Add, w32, r9, rdx)
            e.MovRM(w64, rax, masm_x64.Mem.Indexed(rax, r9, masm_x64.Scale.S8, t.buckets + i32(layout.FrameWordBytes)))
        } else {
            e.MovImm64(rax, Trunc[i64](word.True))
        }
        e.JmpRelax(done)
    } else {
        IndexObjectMiss(e, tag, slow)
    }
    e.Bind(miss)
    e.MovImm64(rax, Trunc[i64](if get { word.Undefined } else { word.False }))
    e.JmpRelax(done)
    e.Bind(slow)
}

IndexObjectMiss(e: mut masm_x64.Enc, tag: masm_x64.Mem, slow: masm_x64.Label) {
    w32 := masm_x64.Width.W32
    key := masm_x64.Gpr.Rax
    cage_base := masm_x64.Gpr.R14
    e.AluMI(masm_x64.AluOp.Cmp, w32, tag, Trunc[i32](word.HiObject))
    e.JccRelax(masm_x64.Cond.Ne, slow)
    e.TestRR(w32, key, key)
    e.JccRelax(masm_x64.Cond.E, slow)
    e.TestMI(masm_x64.Width.W8, masm_x64.Mem.Indexed(cage_base, key, masm_x64.Scale.S8, Trunc[i32](cage.OffGc)), Trunc[i32](cage.GcPublic))
    e.JccRelax(masm_x64.Cond.Ne, slow)
    e.AluMI(masm_x64.AluOp.Cmp, w32, masm_x64.Mem.Indexed(cage_base, key, masm_x64.Scale.S8, Trunc[i32](cage.OffOverflow)), 0)
    e.JccRelax(masm_x64.Cond.Ne, slow)
}
