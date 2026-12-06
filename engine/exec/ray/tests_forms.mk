// Why: Verifies Ray dispatch calling conventions for value-form and frame-form `Rt` fallbacks and constant atom lookups.
// What: Two `test` blocks checking input value forms, `(h, vs, fp, pc, code)` frame-form arguments, and `RayRt.ConstAtom`.
// How: Executes single hand-encoded instructions through `ray_gen.RunFrame` in minimal 4-register frames.

import oct_front.lumen
import oct_front.spectrum.ops
import oct_heap.roots
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import ray_gen
import rt
import runtime

// The registers RunCode's frame holds, r0 (`this`) to r4.
const FormRegs: int = 5

// Runs raw `code` through ray_gen's RunFrame in a fresh frame of 4 registers whose r1 and r2 hold `x` and `y`, with
// no constants; returns the frame's result, or none when the push failed or an arm wrote a sentinel or the Fallback
// word to a register.
RunCode(h: mut roots.Heap, vs: mut stack.VmStack, code: []u8, x: word.Value, y: word.Value): ?word.Value {
    fp := h.Cx().vm_sp
    f := runtime.CallFrame(
        fn_index: 0,
        arity: 0,
        regs: 4,
        argc: 0,
        return_state: 0,
        callee: word.Undefined,
        new_target: word.Undefined,
        this: word.Undefined,
        realm: 0,
    )
    if runtime.PushFrame(h, vs, &f) != word.Undefined {
        return none
    }
    runtime.Prologue(vs, fp, 0, 4, 0)
    vs.WriteReg(fp, 1, x)
    vs.WriteReg(fp, 2, y)
    var consts: [0]u8 = []
    var thrown: u32 = 0
    res := ray_gen.RunFrame(h, vs, fp, consts[..], code, 0, mut thrown)
    var clean := true
    for r in 0..FormRegs {
        clean = clean && vs.ReadReg(fp, Cast[u32](r)) < rt.Fallback
    }
    _ = runtime.PopFrame(h.CxMut(), &*vs, fp)
    if !clean {
        return none
    }
    return some(res)
}

// `ins` for `op` at width `w`, then Return r`ret`.
Code(a: &Arena, op: ops.Op, ins: []lumen.Operand, w: lumen.OperandWidth, ret: u32): lumen.LumenError!List[u8] from a {
    var out := List[u8].New(a)
    _ = try lumen.EncodeInstructionWithWidth(op, ins, w, mut out)
    _ = try lumen.EncodeInstruction(ops.Op.Return, [lumen.OpReg(ret)][..], mut out)
    return out
}

test "Ray reaches value-form fallbacks with each input in its Ray form, and frame-form ones with (h, vs, fp, pc, code)" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var vs := stack.VmStack.New(stack.DefaultVmStackReserveBytes, stack.DefaultVmStackInitCommitBytes).Must()
    var c_blk := trusted.AgentBlock.NewUnpublished().Must()
    defer {
        _ = c_blk.Free()
    }
    var c := c_blk.Split()
    pk_c := c.AgentPoke()
    Assert(runtime.StartAgentLimits(c.CxMut(), pk_c, &vs))
    var h := roots.Heap.Of(mut c)
    u := word.Undefined
    narrow := lumen.OperandWidth.Narrow

    // An Imm input at every width: LdInt's case reads the decoded i32 as its int32 word, and the arm writes it to the
    // destination (the value-form GenericLdInt comes from the fallback-only dispatch fixture).
    for w in [narrow, lumen.OperandWidth.Wide, lumen.OperandWidth.ExtraWide] {
        ldi := Code(&a, ops.Op.LdInt, [lumen.OpReg(3), lumen.OpImm(-7)][..], w, 3).Must()
        Assert(RunCode(mut h, mut vs, ldi.Items(), u, u).Must() == word.BoxInt32(-7))
    }
    // A register and an Imm: AddImm's int32 case answers; a non-number reaches its fallback, which may run script
    // and so takes the frame form (the MayRunScript ruling) and leaves the loop for the environment at its own offset
    // (the Fallback word, the offset in the loop's `thrown`), writing no register.
    addi := Code(&a, ops.Op.AddImm, [lumen.OpReg(3), lumen.OpReg(1), lumen.OpImm(5), lumen.OpSlot(0)][..], narrow, 3).Must()
    Assert(RunCode(mut h, mut vs, addi.Items(), word.BoxInt32(1), u).Must() == word.BoxInt32(6))
    Assert(RunCode(mut h, mut vs, addi.Items(), u, u).Must() == rt.Fallback)

    // Frame form, no case, two destinations: GetPending's fallback leaves the loop for the environment, which moves
    // the pending exception (runtime/drive.mk); the loop writes no register, `cx.pending` is untouched.
    h.CxMut().pending = word.BoxInt32(5)
    gp := Code(&a, ops.Op.GetPending, [lumen.OpReg(3), lumen.OpReg(4)][..], lumen.OperandWidth.Wide, 4).Must()
    Assert(RunCode(mut h, mut vs, gp.Items(), u, u).Must() == rt.Fallback)
    Assert(h.Cx().pending == word.BoxInt32(5))
    h.CxMut().pending = u
    // Frame form after the cases: JmpTrue on a string needs ToBoolean's cell read, so both cases fail and the frame-form
    // GenericJmpTrue leaves the loop for the environment (ToBoolean over the cell) with no jump taken.
    // JmpTrue r1, +5; Return r1; Return r2.
    var jt := List[u8].New(&a)
    _ = lumen.EncodeInstruction(ops.Op.JmpTrue, [lumen.OpReg(1), lumen.OpJump(5)][..], mut jt).Must()
    _ = lumen.EncodeInstruction(ops.Op.Return, [lumen.OpReg(1)][..], mut jt).Must()
    _ = lumen.EncodeInstruction(ops.Op.Return, [lumen.OpReg(2)][..], mut jt).Must()
    s := word.EncodeString(4).Must()
    Assert(RunCode(mut h, mut vs, jt.Items(), s, word.BoxInt32(9)).Must() == rt.Fallback)
    // Its cases still answer without the fallback: taken, and not taken.
    Assert(RunCode(mut h, mut vs, jt.Items(), word.True, word.BoxInt32(9)).Must() == word.BoxInt32(9))
    Assert(RunCode(mut h, mut vs, jt.Items(), word.False, word.BoxInt32(9)).Must() == word.False)
    vs.Release()
}

test "RayRt.ConstAtom gives a value-form fallback an atom constant's id, NoAtom for anything else" {
    // Two constant entries (lumen/image.mk's layout): an atom whose `a` (offset 12) is 77, then a double.
    var consts: [64]u8 = [u8(0); 64]
    consts[12] = 77
    consts[28] = lumen.ConstTagToU8(lumen.ConstTag.Atom)
    consts[32 + 28] = lumen.ConstTagToU8(lumen.ConstTag.Double)
    Assert(runtime.RayRt.ConstAtom(consts[..], 0) == 77)
    // Not an atom, and an index past the section: NoAtom, never a read out of bounds.
    Assert(runtime.RayRt.ConstAtom(consts[..], 1) == runtime.NoAtom)
    Assert(runtime.RayRt.ConstAtom(consts[..], 2) == runtime.NoAtom)
    Assert(runtime.RayRt.ConstAtom(consts[..], 0xFFFF_FFFF) == runtime.NoAtom)
}
