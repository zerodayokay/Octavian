// Why: Tests switch key decoding, `SwitchCompletion`, `BindThis`, and `Debugger`/rest/throw `Rt` fallbacks.
// What: Three `test` blocks covering `SwitchIntKey`, `GenericSwitchCompletion`/corrupt-frame errors, and `GenericBindThis`/`GenericDebugger`.
// How: Exercises `Rt` methods against hand-encoded narrow Lumen instructions and an unpublished `AgentBlock` heap.

import oct_front.spectrum.ops
import oct_heap.roots
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import oct_object.closure
import runtime
import stdmath = std.math

test "RT1a: a switch's int32 key is the int32 a Number equals, -0 included; NaN, fractions and non-Numbers have none" {
    Assert(SwitchIntKey(word.BoxInt32(-3)).Must() == 0xFFFF_FFFD)
    Assert(SwitchIntKey(word.Box(2.0)).Must() == 2)
    Assert(SwitchIntKey(word.Box(-0.0)).Must() == 0)
    Assert(SwitchIntKey(word.Box(-2147483648.0)).Must() == 0x8000_0000)
    Assert(SwitchIntKey(word.Box(2.5)).IsNone() && SwitchIntKey(word.Box(stdmath.Nan)).IsNone())
    Assert(SwitchIntKey(word.Box(2147483648.0)).IsNone() && SwitchIntKey(word.Box(-2147483649.0)).IsNone())
    Assert(SwitchIntKey(word.Undefined).IsNone() && SwitchIntKey(word.True).IsNone())
}

test "RT1a: SwitchCompletion rethrows a throw completion; the switches fail cleanly on a corrupt frame" {
    var c_blk := trusted.AgentBlock.NewUnpublished().Must()
    defer {
        _ = c_blk.Free()
    }
    var c := c_blk.Split()
    var h := roots.Heap.Of(mut c)
    var vs := stack.VmStack.New(stack.DefaultVmStackReserveBytes, stack.DefaultVmStackInitCommitBytes).Must()
    sw := ops.OpCode(ops.Op.SwitchCompletion)
    // `SwitchCompletion kind=r1, val=r2, k=0`.
    code: [4]u8 = [sw, 1, 2, 0]
    // A throw completion (oct_front.lumen's CompletionThrow, 1): `val` becomes the pending exception, then EXC.
    vs.WriteReg(0, 1, word.BoxInt32(1))
    vs.WriteReg(0, 2, word.BoxInt32(9))
    Assert(Rt.GenericSwitchCompletion(mut h, mut vs, 0, 0, code[..]) == word.Exc && h.Cx().pending == word.BoxInt32(9))
    // Any other kind reads the table, which a Heap with no code table cannot reach: an internal error.
    vs.WriteReg(0, 1, word.BoxInt32(0))
    Assert(Rt.GenericSwitchCompletion(mut h, mut vs, 0, 0, code[..]) == word.Exc)
    Assert(runtime.PlaceholderKind(h.Cx().pending).Must() == runtime.ErrorKind.Internal)
    // A kind that is no int32 only a corrupt frame holds.
    vs.WriteReg(0, 1, word.Undefined)
    h.CxMut().pending = word.Undefined
    Assert(Rt.GenericSwitchCompletion(mut h, mut vs, 0, 0, code[..]) == word.Exc && runtime.PlaceholderKind(h.Cx().pending).IsSome())
    // Each switch refuses an instruction of another op at `pc`.
    si := ops.OpCode(ops.Op.SwitchInt)
    ss := ops.OpCode(ops.Op.SwitchStr)
    int_code: [3]u8 = [si, 1, 0]
    str_code: [3]u8 = [ss, 1, 0]
    Assert(Rt.GenericSwitchInt(mut h, mut vs, 0, 0, str_code[..]) == word.Exc)
    Assert(Rt.GenericSwitchStr(mut h, mut vs, 0, 0, int_code[..]) == word.Exc)
    Assert(Rt.GenericSwitchCompletion(mut h, mut vs, 0, 0, int_code[..]) == word.Exc)
    // With no code table, no table: an internal error, never a jump.
    Assert(Rt.GenericSwitchInt(mut h, mut vs, 0, 0, int_code[..]) == word.Exc)
    Assert(Rt.GenericSwitchStr(mut h, mut vs, 0, 0, str_code[..]) == word.Exc)
    vs.Release()
}

test "RT1a: BindThis binds an unbound this and leaves a bound one to the environment; Debugger goes on; rest and the throws leave" {
    var c_blk := trusted.AgentBlock.NewUnpublished().Must()
    defer {
        _ = c_blk.Free()
    }
    var c := c_blk.Split()
    var h := roots.Heap.Of(mut c)
    var vs := stack.VmStack.New(stack.DefaultVmStackReserveBytes, stack.DefaultVmStackInitCommitBytes).Must()
    no_code: [0]u8 = []
    // `BindThis d=r0, s=r1` (9.1.1.3.1): the TDZ special in `this` becomes `s`'s value and the next pc is answered.
    bt := ops.OpCode(ops.Op.BindThis)
    code: [3]u8 = [bt, 0, 1]
    vs.WriteReg(0, 0, closure.TdzSpecial)
    vs.WriteReg(0, 1, word.BoxInt32(7))
    Assert(Rt.GenericBindThis(mut h, mut vs, 0, 0, code[..]) == 3 && vs.ReadReg(0, 0) == word.BoxInt32(7))
    // Bound already: the ReferenceError is the environment's (NeedsEnv), and `this` keeps its value.
    vs.WriteReg(0, 1, word.BoxInt32(8))
    Assert(IsFallback(Rt.GenericBindThis(mut h, mut vs, 0, 0, code[..])) && vs.ReadReg(0, 0) == word.BoxInt32(7))
    // Another op at `pc` is a corrupt frame.
    Assert(Rt.GenericBindThis(mut h, mut vs, 0, 0, no_code[..]) == word.Exc)
    // Debugger (14.16.1 step 2): no debugging facility, so the next pc; another op at `pc` is a corrupt frame.
    dbg: [2]u8 = [ops.OpCode(ops.Op.Nop), ops.OpCode(ops.Op.Debugger)]
    Assert(Rt.GenericDebugger(mut h, mut vs, 0, 1, dbg[..]) == 2)
    Assert(Rt.GenericDebugger(mut h, mut vs, 0, 0, dbg[..]) == word.Exc)
    // CreateRest allocates and the throws make an Error: each leaves for the environment.
    for w in [Rt.GenericCreateRest(mut h, mut vs, 0, 0, no_code[..]), Rt.GenericThrowConstAssign(mut h, mut vs, 0, 0, no_code[..]), Rt.GenericThrowTypeError(mut h, mut vs, 0, 0, no_code[..]), Rt.GenericThrowReferenceError(mut h, mut vs, 0, 0, no_code[..])] {
        Assert(IsFallback(w))
    }
    vs.Release()
}
