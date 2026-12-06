// Why: the generated RunFrame loop must dispatch every opcode and operand width accurately without leaving sentinels in JS registers.
// What: helpers Program, Exec, Bin, SmokeOperands, and a test verifying arithmetic, constant/branch decoding, Wide/ExtraWide prefixes, invalid opcodes, and an all-opcode smoke pass.
// How: pushes a 4-register CallFrame onto VmStack, invokes RunFrame, and verifies every register stays below rt.Fallback.

import oct_front.lumen
import oct_front.spectrum.ops
import oct_front.spectrum.sem
import oct_heap.roots
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import oct_object.value
import rt
import runtime

// Instruction bytes, at their smallest width, with Return r`ret` after them.
Program(a: &Arena, ins: []lumen.Operand, op: ops.Op, ret: u32): lumen.LumenError!List[u8] from a {
    var out := List[u8].New(a)
    _ = try lumen.EncodeInstruction(op, ins, mut out)
    _ = try lumen.EncodeInstruction(ops.Op.Return, [lumen.OpReg(ret)][..], mut out)
    return out
}

// Runs `code` in a fresh frame of 4 registers whose r1 and r2 hold `x` and `y`, with no constants; none when the
// push throws or a register is left holding a sentinel.
Exec(h: mut roots.Heap, vs: mut stack.VmStack, code: []u8, x: word.Value, y: word.Value): ?word.Value {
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
    res := RunFrame(h, vs, fp, consts[..], code, 0, mut thrown)
    // No arm may leave a sentinel or the Fallback word in a register.
    var clean := true
    for r in 0..5 {
        clean = vs.ReadReg(fp, Cast[u32](r)) < rt.Fallback && clean
    }
    _ = runtime.PopFrame(h.CxMut(), &*vs, fp)
    if !clean {
        return none
    }
    return some(res)
}

// A binary op r3 = r1 op r2, then Return r3.
Bin(a: &Arena, op: ops.Op): lumen.LumenError!List[u8] from a {
    return try Program(a, [lumen.OpReg(3), lumen.OpReg(1), lumen.OpReg(2), lumen.OpSlot(0)][..], op, 3)
}

// The operands of `op` for a smoke run: registers 1, a jump to the next instruction, other operands 0.
SmokeOperands(a: &Arena, op: ops.Op): OutOfMemory!List[lumen.Operand] from a {
    row := ops.OpMetaOf(op)
    var out := List[lumen.Operand].New(a)
    len := lumen.InstructionSize(op, lumen.OperandWidth.Narrow)
    for i in 0..Cast[int](row.operand_count) {
        o := match row.operands[i] {
            sem.OperandKind.Reg { lumen.OpReg(1) }
            sem.OperandKind.RegRun { lumen.OpRegRun(1, 1) }
            sem.OperandKind.Imm { lumen.OpImm(1) }
            sem.OperandKind.Const { lumen.OpConst(0) }
            sem.OperandKind.Slot { lumen.OpSlot(0) }
            sem.OperandKind.Jump { lumen.OpJump(Cast[i32](len)) }
            sem.OperandKind.Intrinsic { lumen.OpIntrinsic(0) }
            sem.OperandKind.Capture { lumen.OpCapture(0) }
            sem.OperandKind.Index { lumen.OpIndex(0) }
            sem.OperandKind.None { lumen.OpIndex(0) }
        }
        try out.Push(o)
    }
    return out
}

test "RunFrame: the generated S arms run Spectrum's cases inline, fall back out of line, decode every width" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var vs := stack.VmStack.New(stack.DefaultVmStackReserveBytes, stack.DefaultVmStackInitCommitBytes).Must()
    var blk := trusted.AgentBlock.NewUnpublished().Must()
    defer {
        _ = blk.Free()
    }
    var c := blk.Split()
    pk_c := c.AgentPoke()
    Assert(runtime.StartAgentLimits(c.CxMut(), pk_c, &vs))
    var h := roots.Heap.Of(mut c)
    i := word.BoxInt32
    // Int32 fast paths, the double case on overflow, and the fallback (Fallback ends the frame).
    Assert(Exec(mut h, mut vs, Bin(&a, ops.Op.Add).Must().Items(), i(19), i(23)).Must() == i(42))
    Assert(Exec(mut h, mut vs, Bin(&a, ops.Op.Add).Must().Items(), i(2147483647), i(1)).Must() == word.Box(2147483648.0))
    Assert(Exec(mut h, mut vs, Bin(&a, ops.Op.Mul).Must().Items(), i(6), i(7)).Must() == i(42))
    Assert(value.IsNegZero(Exec(mut h, mut vs, Bin(&a, ops.Op.Mul).Must().Items(), i(0), i(-1)).Must()))
    Assert(Exec(mut h, mut vs, Bin(&a, ops.Op.Div).Must().Items(), i(5), i(2)).Must() == word.Box(2.5))
    Assert(Exec(mut h, mut vs, Bin(&a, ops.Op.Lt).Must().Items(), i(3), i(9)).Must() == word.True)
    Assert(Exec(mut h, mut vs, Bin(&a, ops.Op.Add).Must().Items(), word.Undefined, word.Null).Must() == rt.Fallback)
    // A constant Ray cannot materialize inline (here, none in the pool; in scripts, ConstTag.BigInt) reaches no case
    // and no register: LdConst's fallback leaves for the environment (Fallback).
    ldc := Program(&a, [lumen.OpReg(3), lumen.OpConst(0)][..], ops.Op.LdConst, 3).Must()
    Assert(Exec(mut h, mut vs, ldc.Items(), i(1), i(2)).Must() == rt.Fallback)
    // Not runs ToBoolean inline.
    not := Program(&a, [lumen.OpReg(3), lumen.OpReg(1)][..], ops.Op.Not, 3).Must()
    Assert(Exec(mut h, mut vs, not.Items(), i(0), word.Undefined).Must() == word.True)
    // JmpTrue: taken skips the Throw; not taken reaches it (EXC, the register's value pending).
    var jt := List[u8].New(&a)
    _ = lumen.EncodeInstruction(ops.Op.JmpTrue, [lumen.OpReg(1), lumen.OpJump(5)][..], mut jt).Must()
    _ = lumen.EncodeInstruction(ops.Op.Throw, [lumen.OpReg(1)][..], mut jt).Must()
    _ = lumen.EncodeInstruction(ops.Op.Return, [lumen.OpReg(2)][..], mut jt).Must()
    Assert(Exec(mut h, mut vs, jt.Items(), i(1), i(5)).Must() == i(5))
    Assert(Exec(mut h, mut vs, jt.Items(), i(0), i(5)).Must() == word.Exc && h.Cx().pending == i(0))
    // Wide and ExtraWide prefixes: LdInt's immediate at 2 and 4 bytes, through the second match.
    wide := Program(&a, [lumen.OpReg(3), lumen.OpImm(-300)][..], ops.Op.LdInt, 3).Must()
    Assert(wide.Items()[0] == lumen.PrefixWide && Exec(mut h, mut vs, wide.Items(), i(0), i(0)).Must() == i(-300))
    xw := Program(&a, [lumen.OpReg(3), lumen.OpImm(100_000)][..], ops.Op.LdInt, 3).Must()
    Assert(xw.Items()[0] == lumen.PrefixExtraWide && Exec(mut h, mut vs, xw.Items(), i(0), i(0)).Must() == i(100_000))
    var wj := List[u8].New(&a)
    _ = lumen.EncodeInstructionWithWidth(ops.Op.Jmp, [lumen.OpJump(4)][..], lumen.OperandWidth.Wide, mut wj).Must()
    _ = lumen.EncodeInstruction(ops.Op.Return, [lumen.OpReg(1)][..], mut wj).Must()
    Assert(Exec(mut h, mut vs, wj.Items(), i(8), i(0)).Must() == i(8))
    // Break: DebugBreak's stub answers 0xFF, a prefix, which the arm refuses: the frame ends (no loop).
    brk := [ops.OpCode(ops.Op.Break), ops.OpCode(ops.Op.Return), 1]
    Assert(Exec(mut h, mut vs, brk[..], i(1), i(0)).Must() == rt.Fallback)
    // A byte past Op, and a prefix before a prefix, are internal errors.
    bad: [2]u8 = [200, 0]
    Assert(Exec(mut h, mut vs, bad[..], i(1), i(0)).Must() == rt.Fallback)
    pp := [lumen.PrefixWide, lumen.PrefixWide, 0, 0]
    Assert(Exec(mut h, mut vs, pp[..], i(1), i(0)).Must() == rt.Fallback)

    // Every opcode's arm runs, at its smallest width, and leaves no sentinel or Fallback word in a register.
    // Every opcode has an arm and its slow path by construction: the generator
    // emits one arm per `ops.AllOps`, and each arm names its `Slow<Op>`, so a missing `Ray` group line fails to
    // compile.
    for op in ops.AllOps {
        ins := SmokeOperands(&a, op).Must()
        code := Program(&a, ins.Items(), op, 1).Must()
        _ = Exec(mut h, mut vs, code.Items(), i(1), i(2)).Must()
    }
    vs.Release()
}
