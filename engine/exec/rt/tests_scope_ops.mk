// Why: Tests `LoadCallee`, `TdzChecked`, and `Rt.GenericLdCallee` with narrow, wide, and truncated instructions.
// What: Three `test` blocks covering `LoadCallee`, `TdzChecked`, and `Rt.GenericLdCallee`.
// How: Exercises `lumen.DecodeInstruction` over narrow and `0xFE`-prefixed wide encodings on a live `VmStack`.

import oct_front.spectrum.ops
import oct_heap.roots
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import oct_object.closure
import runtime

test "LoadCallee writes frame cell 5 to the instruction's register and answers the next pc; garbage is none (G1)" {
    var vs := stack.VmStack.New(stack.DefaultVmStackReserveBytes, stack.DefaultVmStackInitCommitBytes).Must()
    fp: u64 = 64
    callee := word.EncodeObjectUnchecked(42)
    vs.WriteFrameCell(fp, stack.CellCallee, callee)
    vs.WriteReg(fp, 3, word.Undefined)
    // LdCallee at pc 1, narrow and with a Wide prefix.
    narrow: [3]u8 = [ops.OpCode(ops.Op.Nop), ops.OpCode(ops.Op.LdCallee), 3]
    Assert(LoadCallee(mut vs, fp, 1, narrow[..]).Must() == 3)
    Assert(vs.ReadReg(fp, 3) == callee)
    vs.WriteReg(fp, 300, word.Undefined)
    wide: [4]u8 = [0xFE, ops.OpCode(ops.Op.LdCallee), 0x2C, 0x01]
    Assert(LoadCallee(mut vs, fp, 0, wide[..]).Must() == 4)
    Assert(vs.ReadReg(fp, 300) == callee)
    // A truncated instruction or one with another operand count is refused, writing nothing.
    vs.WriteReg(fp, 3, word.Undefined)
    Assert(LoadCallee(mut vs, fp, 1, narrow[0..2]).IsNone())
    two: [3]u8 = [ops.OpCode(ops.Op.Mov), 3, 4]
    Assert(LoadCallee(mut vs, fp, 0, two[..]).IsNone())
    Assert(vs.ReadReg(fp, 3) == word.Undefined)
    vs.Release()
}

test "TdzChecked passes a value through and throws a ReferenceError on the TDZ special (CL5, V7)" {
    var c_blk := trusted.AgentBlock.NewUnpublished().Must()
    defer {
        _ = c_blk.Free()
    }
    var c := c_blk.Split()
    var h := roots.Heap.Of(mut c)
    seven := word.BoxInt32(7)
    Assert(TdzChecked(mut h, seven) == seven)
    Assert(TdzChecked(mut h, word.Undefined) == word.Undefined)
    Assert(TdzChecked(mut h, closure.TdzSpecial) == word.Exc)
    Assert(runtime.PlaceholderKind(h.Cx().pending).Must() == runtime.ErrorKind.ReferenceError)
    Assert(TdzChecked(mut h, word.Uninitialized) == word.Exc)
}

test "Rt.GenericLdCallee runs LoadCallee and answers an internal error on a corrupt frame (G1)" {
    var c_blk := trusted.AgentBlock.NewUnpublished().Must()
    defer {
        _ = c_blk.Free()
    }
    var c := c_blk.Split()
    var h := roots.Heap.Of(mut c)
    var vs := stack.VmStack.New(stack.DefaultVmStackReserveBytes, stack.DefaultVmStackInitCommitBytes).Must()
    fp: u64 = 64
    callee := word.EncodeObjectUnchecked(42)
    vs.WriteFrameCell(fp, stack.CellCallee, callee)
    code: [2]u8 = [ops.OpCode(ops.Op.LdCallee), 3]
    Assert(Rt.GenericLdCallee(mut h, mut vs, fp, 0, code[..]) == 2)
    Assert(vs.ReadReg(fp, 3) == callee)
    Assert(Rt.GenericLdCallee(mut h, mut vs, fp, 0, code[0..1]) == word.Exc)
    Assert(runtime.PlaceholderKind(h.Cx().pending).Must() == runtime.ErrorKind.Internal)
    vs.Release()
}
