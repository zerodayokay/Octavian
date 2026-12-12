// Why: Tests `Fallback` sentinel predicates, `ReadCodeByte`, `DebugBreak`, control fallbacks, and `GenericLoop` error handling.
// What: Two `test` blocks covering `Rt` stub forms, control fallbacks, and `GenericLoop` target decoding.
// How: Invokes `Rt` methods directly with hand-built opcode slices and verifies `InternalError` placeholders on corrupt instructions.

import oct_front.spectrum.ops
import oct_heap.roots
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import runtime

test "Rt stubs in their forms: Fallback for the L0 spike's, an internal error for unwritten rows, the control fallbacks Ray runs" {
    Assert(Layer() >= 1)
    Assert(Fallback < word.Exc)
    Assert(IsFallback(Fallback))
    Assert(!IsFallback(word.Undefined))
    Assert(!IsFallback(word.Exc))

    // ReadCodeByte reads the code slice it is given, 0xFF (no opcode) past it; a frame-form fallback that decodes
    // its operands (GenericJmp, below) fails as an internal error on code that holds no Jmp at `pc`. The code of a
    // running frame is read in oct_exec.ray's tests, through Run.
    no_code: [0]u8 = []
    one_byte: [1]u8 = [0x00]
    Assert(Rt.ReadCodeByte(&one_byte, 0) == 0x00 && Rt.ReadCodeByte(&one_byte, 1) == 0xFF && Rt.ReadCodeByte(&no_code, 0) == 0xFF)
    var blk := trusted.AgentBlock.NewUnpublished().Must()
    defer {
        _ = blk.Free()
    }
    var c := blk.Split()
    Assert(Rt.DebugBreak(c.CxMut(), 0) == 0xFF)

    var h := roots.Heap.Of(mut c)
    u := word.Undefined
    {
        var vs := stack.VmStack.New(stack.DefaultVmStackReserveBytes, stack.DefaultVmStackInitCommitBytes).Must()
        defer vs.Release()
        // L0 spike stubs keep returning Fallback: value-form fallbacks take each input in its Ray form (03 3.1); one
        // that may run script takes the frame form (the MayRunScript ruling; oct_front.spectrum/gens' forms.mk).
        Assert(IsFallback(Rt.GenericAdd(mut h, mut vs, 0, 0, &no_code)))
        Assert(IsFallback(Rt.GenericTypeOf(mut h, u)))
        Assert(IsFallback(Rt.GenericGetNamed(mut h, mut vs, 0, 0, &no_code)))
        Assert(IsFallback(Rt.GenericDeleteKeyed(mut h, mut vs, 0, 0, &no_code)))
        // A frame-form fallback that needs the environment leaves the loop with Fallback alone: the loop reports its
        // offset (ray.Step's `thrown`), so nothing is written to the VM stack.
        Assert(IsFallback(Rt.GenericCall(mut h, mut vs, 0, 9, &no_code)))
        Assert(IsFallback(Rt.GenericGetGlobal(mut h, mut vs, 0, 11, &no_code)))

        // LdHole writes the TDZ special; CheckTdz passes a value and leaves for the environment on the hole.
        Assert(Rt.GenericLdHole(mut h) == word.Hole)
        Assert(Rt.GenericCheckTdz(mut h, word.BoxInt32(1), 0) == word.Undefined && IsFallback(Rt.GenericCheckTdz(mut h, word.Hole, 0)))
        // Corrupt-frame Jmp fails as an internal error: EXC with Internal pending.
        Assert(IsFallback(Rt.GenericCallSpread(mut h, mut vs, 0, 0, &no_code)))
        Assert(IsFallback(Rt.GenericYield(mut h, mut vs, 0, 0, &no_code)))
        Assert(IsFallback(Rt.GenericDynamicImport(mut h, mut vs, 0, 0, &no_code)))
        for w in [Rt.GenericJmp(mut h, mut vs, 0, 0, &no_code), Rt.GenericJmp(mut h, mut vs, 0, 0, &one_byte)] {
            Assert(w == word.Exc)
            Assert(runtime.PlaceholderKind(h.Cx().pending).Must() == runtime.ErrorKind.Internal)
        }
        // Nop's fallback has a body: nothing happens and it answers undefined.
        Assert(Rt.GenericNop(mut h) == word.Undefined)
    }

    // Control fallbacks for fallback-only dispatch: moves, constants, Return, Throw.
    seven := word.BoxInt32(7)
    Assert(Rt.GenericMov(mut h, seven) == seven)
    Assert(Rt.GenericLdInt(mut h, 7) == seven)
    Assert(Rt.GenericLdInt(mut h, -300) == word.BoxInt32(-300))
    Assert(Rt.GenericLdConst(mut h, seven) == seven)
    Assert(Rt.GenericReturn(mut h, seven) == seven)
    Assert(Rt.GenericLdUndef(mut h) == word.Undefined)
    Assert(Rt.GenericLdNull(mut h) == word.Null)
    Assert(Rt.GenericLdTrue(mut h) == word.True)
    Assert(Rt.GenericLdFalse(mut h) == word.False)
    // A constant Ray could not materialize (e.g. BigInt) falls back to the runtime environment.
    Assert(IsFallback(Rt.GenericLdConst(mut h, Fallback)))
    Assert(Rt.GenericThrow(mut h, seven) == word.Exc && h.Cx().pending == seven)
}

test "Loop's fallback answers the loop header, as the case's back-edge does, and fails cleanly on a corrupt frame" {
    var blk := trusted.AgentBlock.NewUnpublished().Must()
    defer {
        _ = blk.Free()
    }
    var c := blk.Split()
    var h := roots.Heap.Of(mut c)
    var vs := stack.VmStack.New(stack.DefaultVmStackReserveBytes, stack.DefaultVmStackInitCommitBytes).Must()
    // Three Nops, then `Loop o=-3, f=0` at offset 3 (opcode, i8 offset, slot): the header is offset 0.
    nop := ops.OpCode(ops.Op.Nop)
    loop := ops.OpCode(ops.Op.Loop)
    code: [6]u8 = [nop, nop, nop, loop, 0xFD, 0x00]
    Assert(Rt.GenericLoop(mut h, mut vs, 0, 3, &code) == 0)
    // An offset past the code, or no Loop at `pc`, is an internal error (a corrupt frame only).
    past: [3]u8 = [loop, 0x05, 0x00]
    Assert(Rt.GenericLoop(mut h, mut vs, 0, 0, &past) == word.Exc)
    Assert(Rt.GenericLoop(mut h, mut vs, 0, 0, &code) == word.Exc)
    Assert(runtime.PlaceholderKind(h.Cx().pending).Must() == runtime.ErrorKind.Internal)
    vs.Release()
}
