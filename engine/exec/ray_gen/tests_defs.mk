// Why: generated Ray handlers for arithmetic, comparison, and control opcodes must follow Spectrum definitions or exit to fallback cleanly.
// What: test helpers StubRan, CondJumpProgram, Un, Imm, and two test blocks covering AddImm, SubImm, ToObject, IsUndef, IsUndefOrNull, ToPropertyKey, JmpNullish, JmpUndef, Loop, ReThrow, and LdInt.
// How: builds small bytecode sequences via oct_front.lumen, runs them through Exec with inputs in r1/r2, and checks return values or rt.Fallback.

import oct_front.lumen
import oct_front.spectrum.ops
import oct_heap.roots
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import oct_object.value
import rt
import runtime

// Generated instruction arms run with r1 and r2 holding inputs.
// A stub fallback returning an internal error shows that no case answered: EXC with the internal placeholder.

// True iff `res` is EXC with the internal-error placeholder pending: the stub fallback ran, no case answered.
StubRan(h: &roots.Heap, res: word.Value): bool {
    if res != word.Exc {
        return false
    }
    k := runtime.PlaceholderKind(h.Cx().pending) else {
        return false
    }
    return k == runtime.ErrorKind.Internal
}

// `op r1, +5; Throw r1; Return r2`: answers r2 when the jump is taken, throws r1 when it falls through.
CondJumpProgram(a: &Arena, op: ops.Op): lumen.LumenError!List[u8] from a {
    var out := List[u8].New(a)
    _ = try lumen.EncodeInstruction(op, [lumen.OpReg(1), lumen.OpJump(5)][..], mut out)
    _ = try lumen.EncodeInstruction(ops.Op.Throw, [lumen.OpReg(1)][..], mut out)
    _ = try lumen.EncodeInstruction(ops.Op.Return, [lumen.OpReg(2)][..], mut out)
    return out
}

// `op r3, r1`, then Return r3.
Un(a: &Arena, op: ops.Op): lumen.LumenError!List[u8] from a {
    return try Program(a, [lumen.OpReg(3), lumen.OpReg(1)][..], op, 3)
}

// `op r3, r1, v` with an Imm and a slot, then Return r3.
Imm(a: &Arena, op: ops.Op, v: i32): lumen.LumenError!List[u8] from a {
    return try Program(a, [lumen.OpReg(3), lumen.OpReg(1), lumen.OpImm(v), lumen.OpSlot(0)][..], op, 3)
}

test "defs/arith and defs/compare in Ray: AddImm, SubImm, ToObject, IsUndef, IsUndefOrNull run their cases" (sys: &System) {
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
    i := word.BoxInt32

    // AddImm and SubImm: int32, overflow to the double case, a double register; anything else is the fallback's.
    add5 := Imm(&a, ops.Op.AddImm, 5).Must()
    Assert(Exec(mut h, mut vs, add5.Items(), i(37), i(0)).Must() == i(42))
    Assert(Exec(mut h, mut vs, add5.Items(), i(2147483645), i(0)).Must() == word.Box(2147483650.0))
    Assert(Exec(mut h, mut vs, add5.Items(), word.Box(1.5), i(0)).Must() == word.Box(6.5))
    // A non-number leaves the loop for the environment (rt's NeedsEnv): the Fallback word, no case answered.
    Assert(Exec(mut h, mut vs, add5.Items(), word.Undefined, i(0)).Must() == rt.Fallback)
    sub3 := Imm(&a, ops.Op.SubImm, 3).Must()
    Assert(Exec(mut h, mut vs, sub3.Items(), i(10), i(0)).Must() == i(7))
    Assert(Exec(mut h, mut vs, sub3.Items(), i(-2147483647), i(0)).Must() == word.Box(-2147483650.0))
    sub0 := Imm(&a, ops.Op.SubImm, 0).Must()
    Assert(value.IsNegZero(Exec(mut h, mut vs, sub0.Items(), word.Box(-0.0), i(0)).Must()))

    // ToObject: an object is itself; a primitive is the fallback's (a TypeError for nullish; any other leaves the loop
    // for the environment, which wraps it).
    obj := word.EncodeObject(9).Must()
    to_obj := Un(&a, ops.Op.ToObject).Must()
    Assert(Exec(mut h, mut vs, to_obj.Items(), obj, i(0)).Must() == obj)
    Assert(Exec(mut h, mut vs, to_obj.Items(), i(1), i(0)).Must() == rt.Fallback)

    // IsUndef and IsUndefOrNull always answer from a case, never their stub fallbacks.
    is_u := Un(&a, ops.Op.IsUndef).Must()
    Assert(Exec(mut h, mut vs, is_u.Items(), word.Undefined, i(0)).Must() == word.True)
    Assert(Exec(mut h, mut vs, is_u.Items(), word.Null, i(0)).Must() == word.False)
    Assert(Exec(mut h, mut vs, is_u.Items(), i(0), i(0)).Must() == word.False)
    is_n := Un(&a, ops.Op.IsUndefOrNull).Must()
    Assert(Exec(mut h, mut vs, is_n.Items(), word.Undefined, i(0)).Must() == word.True)
    Assert(Exec(mut h, mut vs, is_n.Items(), word.Null, i(0)).Must() == word.True)
    Assert(Exec(mut h, mut vs, is_n.Items(), word.False, i(0)).Must() == word.False)
    Assert(Exec(mut h, mut vs, is_n.Items(), obj, i(0)).Must() == word.False)

    // ToPropertyKey: an object's ToPrimitive is handled by the frame-form fallback (the Fallback word), never a
    // case's runtime call.
    to_key := Un(&a, ops.Op.ToPropertyKey).Must()
    Assert(Exec(mut h, mut vs, to_key.Items(), obj, i(0)).Must() == rt.Fallback)
    vs.Release()
}

test "defs/control in Ray: JmpNullish and JmpUndef both ways, Loop's back-edge, ReThrow, LdInt" (sys: &System) {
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
    i := word.BoxInt32

    // Taken answers r2; not taken reaches the Throw (EXC, the tested value pending), never the stub fallback.
    jn := CondJumpProgram(&a, ops.Op.JmpNullish).Must()
    Assert(Exec(mut h, mut vs, jn.Items(), word.Undefined, i(5)).Must() == i(5))
    Assert(Exec(mut h, mut vs, jn.Items(), word.Null, i(5)).Must() == i(5))
    Assert(Exec(mut h, mut vs, jn.Items(), i(0), i(5)).Must() == word.Exc && h.Cx().pending == i(0))
    ju := CondJumpProgram(&a, ops.Op.JmpUndef).Must()
    Assert(Exec(mut h, mut vs, ju.Items(), word.Undefined, i(5)).Must() == i(5))
    Assert(Exec(mut h, mut vs, ju.Items(), word.Null, i(5)).Must() == word.Exc && h.Cx().pending == word.Null)

    // 0: JmpUndef r2, +8; 3: LdUndef r2; 5: Loop -5, f0; 8: Return r1. The first pass falls through, sets r2 and
    // jumps back; the second takes the exit.
    var lp := List[u8].New(&a)
    _ = lumen.EncodeInstruction(ops.Op.JmpUndef, [lumen.OpReg(2), lumen.OpJump(8)][..], mut lp).Must()
    _ = lumen.EncodeInstruction(ops.Op.LdUndef, [lumen.OpReg(2)][..], mut lp).Must()
    _ = lumen.EncodeInstruction(ops.Op.Loop, [lumen.OpJump(-5), lumen.OpSlot(0)][..], mut lp).Must()
    _ = lumen.EncodeInstruction(ops.Op.Return, [lumen.OpReg(1)][..], mut lp).Must()
    Assert(lp.Items()[5] == ops.OpCode(ops.Op.Loop) && lp.Items()[8] == ops.OpCode(ops.Op.Return))
    Assert(Exec(mut h, mut vs, lp.Items(), i(7), i(0)).Must() == i(7))

    // ReThrow throws its register's value, as Throw.
    rethrow := [ops.OpCode(ops.Op.ReThrow), 1]
    Assert(Exec(mut h, mut vs, rethrow[..], i(13), i(0)).Must() == word.Exc && h.Cx().pending == i(13))

    // LdInt answers from its case at the narrow width.
    ld := Program(&a, [lumen.OpReg(3), lumen.OpImm(-9)][..], ops.Op.LdInt, 3).Must()
    Assert(Exec(mut h, mut vs, ld.Items(), i(0), i(0)).Must() == i(-9))
    vs.Release()
}
