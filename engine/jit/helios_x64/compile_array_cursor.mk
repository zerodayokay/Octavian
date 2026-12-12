// Array iterator steps over present elements. A sparse hole, prototype
// getter, typed array, proxy, or completed cursor goes through the shared
// method with its original index. The method advances before Get, so a
// getter that calls iterator.next() observes exactly one advance.

import layout
import masm_x64
import oct_exec.builtins.typedarray
import oct_heap.cage
import oct_heap.word
import oct_object.cell
import oct_object.elements
import oct_object.realm

// Entered with an InstanceGenerator in RAX, its saved next in R8, the
// shape table in R10 and the current realm in R11. No calls or safepoints.
PipeArrayCursor(e: mut masm_x64.Enc, slow: masm_x64.Label, done: masm_x64.Label) {
    c := typedarray.CursorLayout()
    w32 := masm_x64.Width.W32
    w64 := masm_x64.Width.W64
    rax := masm_x64.Gpr.Rax
    rcx := masm_x64.Gpr.Rcx
    rdx := masm_x64.Gpr.Rdx
    r8 := masm_x64.Gpr.R8
    r9 := masm_x64.Gpr.R9
    r10 := masm_x64.Gpr.R10
    r11 := masm_x64.Gpr.R11
    r14 := masm_x64.Gpr.R14
    key := e.NewLabel()
    advance := e.NewLabel()

    e.AluRM(masm_x64.AluOp.Cmp, w64, r8, masm_x64.Mem.Plus(r11, IteratorMethod(realm.IntrinsicId.ArrayIteratorNext)))
    e.JccRelax(masm_x64.Cond.Ne, slow)
    e.Lea(w64, r8, masm_x64.Mem.Indexed(r14, rax, masm_x64.Scale.S8, IselNoDisp))
    e.AluMI(masm_x64.AluOp.Cmp, w32, masm_x64.Mem.Plus(r8, c.tag + IndexTagOff), c.magic)
    e.JccRelax(masm_x64.Cond.Ne, slow)
    e.MovRM(w32, r9, masm_x64.Mem.Plus(r8, c.tag))
    // Keys and values use kinds 0 and 1. Entries create fresh arrays.
    e.AluRI(masm_x64.AluOp.Cmp, w32, r9, i32(typedarray.IterKindValues))
    e.JccRelax(masm_x64.Cond.A, slow)
    e.AluMI(masm_x64.AluOp.Cmp, w32, masm_x64.Mem.Plus(r8, c.target + IndexTagOff), Trunc[i32](word.HiObject))
    e.JccRelax(masm_x64.Cond.Ne, slow)
    e.MovRM(w32, rax, masm_x64.Mem.Plus(r8, c.target))
    IndexBrand(e, rax, slow)
    e.AluRI(masm_x64.AluOp.Cmp, w32, rdx, Trunc[i32](cell.InstanceArray))
    e.JccRelax(masm_x64.Cond.Ne, slow)
    e.Lea(w64, r10, masm_x64.Mem.Indexed(r14, rax, masm_x64.Scale.S8, IselNoDisp))

    // Re-read length and index every time. Both can change in the body.
    len := Trunc[i32](layout.ArrayLength)
    e.AluMI(masm_x64.AluOp.Cmp, w32, masm_x64.Mem.Plus(r10, len + IndexTagOff), Trunc[i32](word.HiInt32))
    e.JccRelax(masm_x64.Cond.Ne, slow)
    e.MovRM(w32, rcx, masm_x64.Mem.Plus(r8, c.index))
    e.MovRM(w32, rdx, masm_x64.Mem.Plus(r10, len))
    ended := e.NewLabel()
    IndexBelow(e, rcx, rdx, ended)
    e.AluRI(masm_x64.AluOp.Cmp, w32, r9, i32(typedarray.IterKindKeys))
    e.JccRelax(masm_x64.Cond.E, key)

    // Slot address depends on both the length and capacity checks. A
    // shift can leave a nonzero start even when the array is still packed.
    e.MovzxRM(w32, r9, masm_x64.Width.W8, masm_x64.Mem.Plus(r10, Trunc[i32](layout.ObjAux8)))
    // Holey Double, Any and Ref32 stores use the same layouts and hole
    // sentinels checked below. The distinct holey Int32 bitmap layout
    // still goes to the protocol helper.
    e.AluRI(masm_x64.AluOp.And, w32, r9, i32(cage.KindMask & ~u8(1)))
    e.MovRM(w32, rax, masm_x64.Mem.Plus(r10, Trunc[i32](layout.ObjElements)))
    e.TestRR(w32, rax, rax)
    e.JccRelax(masm_x64.Cond.E, slow)
    e.Lea(w64, r10, masm_x64.Mem.Indexed(r14, rax, masm_x64.Scale.S8, IselNoDisp))
    e.MovRR(w32, rax, rcx)
    e.MovRM(w32, rdx, masm_x64.Mem.Plus(r10, Trunc[i32](layout.ElemsLength)))
    IndexBelow(e, rax, rdx, slow)
    e.AluRM(masm_x64.AluOp.Add, w32, rax, masm_x64.Mem.Plus(r10, Trunc[i32](layout.ElemsStart)))
    e.JccRelax(masm_x64.Cond.B, slow)
    e.MovRM(w32, rdx, masm_x64.Mem.Plus(r10, Trunc[i32](layout.ElemsCapacity)))
    IndexBelow(e, rax, rdx, slow)
    for kind in [elements.KindPackedInt32, elements.KindPackedAny, elements.KindPackedRef32, elements.KindPackedDouble] {
        skip := e.NewLabel()
        e.AluRI(masm_x64.AluOp.Cmp, w32, r9, i32(kind))
        e.JccRelax(masm_x64.Cond.Ne, skip)
        e.AluMI(masm_x64.AluOp.Cmp, w32, masm_x64.Mem.Plus(r10, Trunc[i32](layout.ObjShapeId)), Trunc[i32](elements.LayoutOfKind(kind)))
        e.JccRelax(masm_x64.Cond.Ne, slow)
        slots := Trunc[i32](layout.ElemsHeaderBytes)
        if kind == elements.KindPackedInt32 || kind == elements.KindPackedRef32 {
            e.MovRM(w32, rax, masm_x64.Mem.Indexed(r10, rax, masm_x64.Scale.S4, slots))
            if kind == elements.KindPackedRef32 {
                e.TestRR(w32, rax, rax)
                e.JccRelax(masm_x64.Cond.E, slow)
            }
            hi := if kind == elements.KindPackedRef32 { word.HiObject } else { word.HiInt32 }
            e.MovImm64(rdx, Trunc[i64](u64(hi) << 32))
            e.AluRR(masm_x64.AluOp.Or, w64, rax, rdx)
        } else {
            e.MovRM(w64, rax, masm_x64.Mem.Indexed(r10, rax, masm_x64.Scale.S8, slots))
            hole := if kind == elements.KindPackedDouble { elements.HoleNaN } else { word.Hole }
            e.MovImm64(rdx, Trunc[i64](hole))
            e.AluRR(masm_x64.AluOp.Cmp, w64, rax, rdx)
            e.JccRelax(masm_x64.Cond.E, slow)
        }
        e.JmpRelax(advance)
        e.Bind(skip)
    }
    e.JmpRelax(slow)

    e.Bind(key)
    e.MovImm64(rax, Trunc[i64](word.BoxInt32(0)))
    e.AluRR(masm_x64.AluOp.Or, w64, rax, rcx)
    e.Bind(advance)
    e.AluRI(masm_x64.AluOp.Add, w32, rcx, 1)
    e.MovMR(w32, masm_x64.Mem.Plus(r8, c.index), rcx)
    e.JmpRelax(done)
    e.Bind(ended)
    PipeCursorEnd(e, c.target, slow, done)
}
