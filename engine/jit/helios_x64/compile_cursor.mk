// A collection step may stay in the caller when the captured next method
// is still an intrinsic, the receiver has its brand, and the table cursor
// points to a live entry in the same generation. Misses enter the protocol
// helper with the original staged arguments and an unchanged cursor.

import layout
import masm_x64
import oct_exec.builtins.collections
import oct_heap.barrier
import oct_heap.word
import oct_object.cell
import oct_object.realm

IteratorMethod(id: realm.IntrinsicId): i32 {
    return Trunc[i32](layout.RealmIntrinsics + int(id) * layout.RealmIntrinsicBytes)
}

// Both the state and the collection reference are reloaded on each step.
// Explicit next calls, deletion and clear can intervene in the loop body.
// Volatile registers only. R8 holds the iterator state, R10 the table,
// R9 the collection instance type and RCX the entry field to return.
PipeIteratorStep(e: mut masm_x64.Enc, off: i32, slow: masm_x64.Label, done: masm_x64.Label) {
    t := collections.OrderedLayout(true)
    c := collections.CursorLayout()
    w32 := masm_x64.Width.W32
    w64 := masm_x64.Width.W64
    size := i32(layout.FrameWordBytes)
    done_off := off + 2 * size
    rax := masm_x64.Gpr.Rax
    rcx := masm_x64.Gpr.Rcx
    rdx := masm_x64.Gpr.Rdx
    r8 := masm_x64.Gpr.R8
    r9 := masm_x64.Gpr.R9
    r10 := masm_x64.Gpr.R10
    r11 := masm_x64.Gpr.R11
    r14 := masm_x64.Gpr.R14
    r15 := masm_x64.Gpr.R15
    rbp := masm_x64.Gpr.Rbp
    array := e.NewLabel()
    is_set := e.NewLabel()
    checked := e.NewLabel()
    on_set := e.NewLabel()

    e.AluMI(masm_x64.AluOp.Cmp, w32, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxInterrupt)), 0)
    e.JccRelax(masm_x64.Cond.Ne, slow)
    e.MovImm64(rax, Trunc[i64](word.False))
    e.AluRM(masm_x64.AluOp.Cmp, w64, rax, masm_x64.Mem.Plus(rbp, done_off))
    e.JccRelax(masm_x64.Cond.Ne, slow)
    e.AluMI(masm_x64.AluOp.Cmp, w32, masm_x64.Mem.Plus(rbp, off + IndexTagOff), Trunc[i32](word.HiObject))
    e.JccRelax(masm_x64.Cond.Ne, slow)
    e.MovRM(w64, r10, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxShapeTable)))
    e.TestRR(w64, r10, r10)
    e.JccRelax(masm_x64.Cond.E, slow)
    e.MovRM(w32, rax, masm_x64.Mem.Plus(rbp, off))
    IndexBrand(e, rax, slow)
    e.MovRR(w32, r9, rdx)
    e.MovRM(w64, r11, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxRealm)))
    e.TestRR(w64, r11, r11)
    e.JccRelax(masm_x64.Cond.E, slow)
    e.MovRM(w64, r8, masm_x64.Mem.Plus(rbp, off + size))
    e.AluRI(masm_x64.AluOp.Cmp, w32, r9, Trunc[i32](cell.InstanceGenerator))
    e.JccRelax(masm_x64.Cond.E, array)
    e.AluRI(masm_x64.AluOp.Cmp, w32, r9, Trunc[i32](cell.InstanceSetIterator))
    e.JccRelax(masm_x64.Cond.E, is_set)
    e.AluRI(masm_x64.AluOp.Cmp, w32, r9, Trunc[i32](cell.InstanceMapIterator))
    e.JccRelax(masm_x64.Cond.Ne, slow)
    e.AluRM(masm_x64.AluOp.Cmp, w64, r8, masm_x64.Mem.Plus(r11, IteratorMethod(realm.IntrinsicId.MapIteratorNext)))
    e.JccRelax(masm_x64.Cond.Ne, slow)
    e.MovRI(w32, r9, Trunc[i32](cell.InstanceMap))
    e.JmpRelax(checked)
    e.Bind(is_set)
    e.AluRM(masm_x64.AluOp.Cmp, w64, r8, masm_x64.Mem.Plus(r11, IteratorMethod(realm.IntrinsicId.SetIteratorNext)))
    e.JccRelax(masm_x64.Cond.Ne, slow)
    e.MovRI(w32, r9, Trunc[i32](cell.InstanceSet))

    // The field selector is zero for keys and one for Map values.
    // Entries need fresh pairs, and Set keys and values share a slot.
    e.Bind(checked)
    e.Lea(w64, r8, masm_x64.Mem.Indexed(r14, rax, masm_x64.Scale.S8, IselNoDisp))
    e.MovRM(w32, rcx, masm_x64.Mem.Plus(r8, c.kind))
    e.AluRI(masm_x64.AluOp.Cmp, w32, rcx, c.values)
    e.JccRelax(masm_x64.Cond.A, slow)
    // Bound the field even if the kind guard is mispredicted.
    e.AluRI(masm_x64.AluOp.And, w32, rcx, c.values)

    // Exhaustion clears the owner through the write barrier. Its slot
    // is then Undefined and no later insertion can revive this iterator.
    e.AluMI(masm_x64.AluOp.Cmp, w32, masm_x64.Mem.Plus(r8, c.collection + IndexTagOff), Trunc[i32](word.HiObject))
    e.JccRelax(masm_x64.Cond.Ne, slow)
    e.MovRM(w32, rax, masm_x64.Mem.Plus(r8, c.collection))
    IndexBrand(e, rax, slow)
    e.AluRR(masm_x64.AluOp.Cmp, w32, rdx, r9)
    e.JccRelax(masm_x64.Cond.Ne, slow)
    e.MovRM(w32, r10, masm_x64.Mem.Indexed(r14, rax, masm_x64.Scale.S8, t.table))
    e.TestRR(w32, r10, r10)
    e.JccRelax(masm_x64.Cond.E, slow)
    e.Lea(w64, r10, masm_x64.Mem.Indexed(r14, r10, masm_x64.Scale.S8, IselNoDisp))
    e.AluMI(masm_x64.AluOp.Cmp, w32, masm_x64.Mem.Plus(r10, Trunc[i32](layout.ObjShapeId)), Trunc[i32](cell.InternalShapeOverflowStore))
    e.JccRelax(masm_x64.Cond.Ne, slow)
    e.MovRM(w32, rax, masm_x64.Mem.Plus(r8, c.generation))
    e.AluRM(masm_x64.AluOp.Cmp, w32, rax, masm_x64.Mem.Plus(r10, Trunc[i32](cell.OffOverflowHash)))
    e.JccRelax(masm_x64.Cond.Ne, slow)
    e.MovRM(w32, rax, masm_x64.Mem.Plus(r8, c.hint))
    e.MovRM(w32, rdx, masm_x64.Mem.Plus(r8, c.capacity))
    e.AluRI(masm_x64.AluOp.Cmp, w32, rdx, c.limit)
    e.JccRelax(masm_x64.Cond.A, slow)
    e.MovRM(w32, r11, masm_x64.Mem.Plus(r10, t.used))
    e.AluRR(masm_x64.AluOp.Cmp, w32, r11, rdx)
    e.JccRelax(masm_x64.Cond.A, slow)
    ended := e.NewLabel()
    IndexBelow(e, rax, r11, ended)
    e.AluRI(masm_x64.AluOp.Cmp, w32, r9, Trunc[i32](cell.InstanceSet))
    e.JccRelax(masm_x64.Cond.E, on_set)
    PipeAdvanceCursor(e, true, slow, done)
    e.Bind(on_set)
    e.MovRI(w32, rcx, 0)
    PipeAdvanceCursor(e, false, slow, done)
    e.Bind(ended)
    PipeCursorEnd(e, c.collection, slow, done)
    e.Bind(array)
    PipeArrayCursor(e, slow, done)
}

// Both cursor stores are bounded scalar counters. No reference or pending
// completion changes until the entry and its sequence number are known.
PipeAdvanceCursor(e: mut masm_x64.Enc, is_map: bool, slow: masm_x64.Label, done: masm_x64.Label) {
    t := collections.OrderedLayout(is_map)
    c := collections.CursorLayout()
    w32 := masm_x64.Width.W32
    w64 := masm_x64.Width.W64
    size := i32(layout.FrameWordBytes)
    rax := masm_x64.Gpr.Rax
    rcx := masm_x64.Gpr.Rcx
    rdx := masm_x64.Gpr.Rdx
    r8 := masm_x64.Gpr.R8
    r9 := masm_x64.Gpr.R9
    r10 := masm_x64.Gpr.R10
    r11 := masm_x64.Gpr.R11

    seq_off := (t.stride - 1) * size
    meta_off := seq_off - size
    // The table contains a header, two buckets per entry, then the entries.
    e.ImulRRI(w32, r9, rdx, t.stride + 2)
    e.AluRI(masm_x64.AluOp.Add, w32, r9, t.header)
    e.AluRM(masm_x64.AluOp.Cmp, w32, r9, masm_x64.Mem.Plus(r10, Trunc[i32](cell.OffOverflowCap)))
    e.JccRelax(masm_x64.Cond.Ne, slow)
    e.ImulRRI(w32, r9, rax, t.stride)
    e.Lea(w32, r9, masm_x64.Mem.Indexed(r9, rdx, masm_x64.Scale.S2, IselNoDisp))
    e.Lea(w64, r10, masm_x64.Mem.Indexed(r10, r9, masm_x64.Scale.S8, t.buckets))
    e.MovImm64(r11, t.live_bit)
    e.TestMR(w64, masm_x64.Mem.Plus(r10, meta_off), r11)
    e.JccRelax(masm_x64.Cond.E, slow)
    e.MovRM(w64, rdx, masm_x64.Mem.Plus(r10, seq_off))
    e.MovRR(w64, r11, rdx)
    e.ShiftRI(masm_x64.ShiftOp.Shr, w64, r11, t.seq_bits)
    e.JccRelax(masm_x64.Cond.Ne, slow)
    e.MovRM(w64, r9, masm_x64.Mem.Indexed(r10, rcx, masm_x64.Scale.S8, IselNoDisp))
    e.AluRI(masm_x64.AluOp.Add, w32, rax, 1)
    // The high word holds the immutable iteration kind.
    e.MovMR(w32, masm_x64.Mem.Plus(r8, c.hint), rax)
    e.MovMR(w64, masm_x64.Mem.Plus(r8, c.last_seq), rdx)
    e.MovRR(w64, rax, r9)
    e.JmpRelax(done)
}

// The last step detaches the iterator, even if the collection later
// grows. A reference overwrite requires an SATB log during marking, so
// defer those stores to the protocol helper. Undefined never needs a
// generational barrier. R8 points at the current owner slot's cell.
PipeCursorEnd(e: mut masm_x64.Enc, owner: i32, slow: masm_x64.Label, done: masm_x64.Label) {
    e.AluMI(masm_x64.AluOp.Cmp, masm_x64.Width.W8, masm_x64.Mem.Plus(masm_x64.Gpr.R15, Trunc[i32](layout.CxBarrierState)), Trunc[i32](barrier.BarrierStateIdle))
    e.JccRelax(masm_x64.Cond.Ne, slow)
    e.TestMI(masm_x64.Width.W32, masm_x64.Mem.Plus(masm_x64.Gpr.R15, Trunc[i32](layout.CxStress)), Trunc[i32](barrier.StressBarrierSlow))
    e.JccRelax(masm_x64.Cond.Ne, slow)
    e.MovImm64(masm_x64.Gpr.Rax, Trunc[i64](word.Undefined))
    e.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(masm_x64.Gpr.R8, owner), masm_x64.Gpr.Rax)
    e.MovImm64(masm_x64.Gpr.Rax, Trunc[i64](word.Hole))
    e.JmpRelax(done)
}
