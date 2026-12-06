// Why: verify that generated lumen/rows metadata matches every Spectrum base opcode specification.
//
// What: test asserting OpCount parity and field-by-field equality between RowOf and ops.OpMetaOf.
//
// How: iterates over all ops.AllOps variants and compares opcode, name, group, operand count, and slot
// kind.

import spectrum.ops

test "lumen/rows emits OpRows for all 159 base opcodes matching ops.OpMetaOf" {
    Assert(Layer() == 1)
    Assert(RowCount == ops.OpCount)
    Assert(OpRows.Len() == ops.OpCount)
    for op in ops.AllOps {
        code := ops.OpCode(op)
        row := RowOf(code).Must()
        meta := ops.OpMetaOf(op)
        Assert(row.opcode == meta.opcode)
        Assert(row.name == meta.name)
        Assert(row.group == meta.group)
        Assert(row.operand_count == meta.operand_count)
        Assert(row.slot_kind == meta.slot_kind)
        Assert(row.fn_mask == meta.fn_mask)
        Assert(row.write_mask == meta.write_mask)
        Assert(row.is_terminator == meta.is_terminator)
        Assert(row.is_backward_jump == meta.is_backward_jump)
        Assert(row.can_throw == meta.can_throw)
        Assert(row.disasm_fmt == meta.disasm_fmt)
        var j: int = 0
        for j < 5 {
            Assert(row.operands[j] == meta.operands[j])
            Assert(row.const_kinds[j] == meta.const_kinds[j])
            j = j + 1
        }
    }
    Assert(RowOf(Cast[u8](RowCount)).IsNone())
}
