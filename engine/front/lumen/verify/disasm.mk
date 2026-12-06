// Why: debugging and tooling need a human-readable disassembly of Lumen bytecode that stays
// automatically synchronized with Spectrum opcodes.
//
// What: DisasmError and Disassemble.
//
// How: decodes each instruction sequentially using generated lumen.rows formatting metadata and
// renders registers, constants, slots, captures, intrinsics, and jump targets.

import lumen
import lumen.rows
import spectrum.ops
import spectrum.sem

// One line per instruction: `<pc>: <Name>[.w|.x] <name>=<value>, ...`, `.w` and `.x` marking a Wide or
// ExtraWide prefix, the names those of the row's disassembly format and each value written by its kind:
//
//   Reg r3   RegRun r3:2 (first register, count)   Imm -5   Const k4   Slot f1   Jump @40 (the absolute
//   target)   Intrinsic %2   Capture c0   Index #1

/// What disassembling can fail with: a code array that does not decode (never panics), or the text's
/// writer (its arena ran out).
export type DisasmError = lumen.LumenError | WriteError

/// Disassembles `rec`'s code into `a`, one line per instruction, each ended by a newline. O(code length).
export Disassemble(a: &Arena, rec: &lumen.CodeRecord): DisasmError!str from a {
    var t := Text.New(a)
    var w := t.Writer()
    code := rec.code.Items()
    var pc: u32 = 0
    for int(pc) < code.Len() {
        ins := try lumen.DecodeInstruction(code, pc)
        try PrintInstr(mut w, &ins)
        try Print(mut w, "\n")
        pc += ins.len
    }
    return t.Done()
}

// Writes one decoded instruction to `w` as a line of Disassemble without its newline. BadOpcode if its
// opcode has no row, which DecodeInstruction never yields.
PrintInstr(w: mut Writer, ins: &lumen.DecodedInstr): DisasmError!void {
    row := rows.RowOf(ops.OpCode(ins.op)) else {
        fail lumen.BadOpcode
    }
    try Print(w, "{pc}: {name}{suffix}", (pc: ins.pc, name: row.name, suffix: WidthSuffix(ins.width)))
    var names := row.disasm_fmt.Split(", ")
    for i in 0..int(ins.operand_count) {
        sep := if i == 0 { " " } else { ", " }
        name := names.Next() else { "" }
        if name.Len() > 0 {
            try Print(w, "{sep}{name}=", (sep, name))
        } else {
            try Print(w, "{sep}", (sep))
        }
        try PrintOperand(w, ins.pc, ins.operands[i])
    }
}

// The mnemonic suffix of an operand width: none, `.w` for Wide, `.x` for ExtraWide.
WidthSuffix(width: lumen.OperandWidth): str {
    return match width {
        lumen.OperandWidth.Narrow { "" }
        lumen.OperandWidth.Wide { ".w" }
        lumen.OperandWidth.ExtraWide { ".x" }
    }
}

// Writes operand `o` of the instruction at `pc` by its kind (the forms in the header comment).
PrintOperand(w: mut Writer, pc: u32, o: lumen.Operand): WriteError!void {
    v := o.val
    match o.kind {
        sem.OperandKind.Reg { try Print(w, "r{v}", (v)) }
        sem.OperandKind.RegRun { try Print(w, "r{v}:{n}", (v, n: o.count)) }
        sem.OperandKind.Imm { try Print(w, "{v}", (v)) }
        sem.OperandKind.Const { try Print(w, "k{v}", (v)) }
        sem.OperandKind.Slot { try Print(w, "f{v}", (v)) }
        sem.OperandKind.Jump { try Print(w, "@{t}", (t: i64(pc) + v)) }
        sem.OperandKind.Intrinsic { try Print(w, "%{v}", (v)) }
        sem.OperandKind.Capture { try Print(w, "c{v}", (v)) }
        sem.OperandKind.Index { try Print(w, "#{v}", (v)) }
        // A decoded operand inside operand_count always has a kind; printed visibly if a row says otherwise.
        sem.OperandKind.None { try Print(w, "_") }
    }
}
