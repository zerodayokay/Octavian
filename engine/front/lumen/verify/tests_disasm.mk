// Why: verify that Disassemble round-trips every opcode at every width and never panics on invalid
// bytecode.
//
// What: disassembler parser helpers and unit tests over all opcodes and generated unit sources.
//
// How: disassembles synthetic single-instruction records at narrow/wide/extra-wide widths plus all
// generated unit records, comparing parsed tokens against DecodeInstruction.

import lumen
import lumen.rows
import prism
import spectrum.ops
import spectrum.sem

// A line of Disassemble read back: its offset, mnemonic, width suffix and operands.
struct Line {
    pc: i64
    name: str
    suffix: str
    count: int
    operands: [5]lumen.Operand
}

// The operand kind a printed value's first byte names, and the rest of the value.
KindOf(v: str): ?(kind: sem.OperandKind, rest: str) from v {
    if v.Len() == 0 {
        return none
    }
    rest := v[1..]
    return match v[0..1] {
        "r" {
            if v.Has(":") { some((kind: sem.OperandKind.RegRun, rest)) } else { some((kind: sem.OperandKind.Reg, rest)) }
        }
        "k" { some((kind: sem.OperandKind.Const, rest)) }
        "f" { some((kind: sem.OperandKind.Slot, rest)) }
        "@" { some((kind: sem.OperandKind.Jump, rest)) }
        "%" { some((kind: sem.OperandKind.Intrinsic, rest)) }
        "c" { some((kind: sem.OperandKind.Capture, rest)) }
        "#" { some((kind: sem.OperandKind.Index, rest)) }
        _ { some((kind: sem.OperandKind.Imm, rest: v)) }
    }
}

// Reads back one printed operand `text` (`name=value`) of the instruction at `pc` whose format name is `want`.
ParseOperand(text: str, want: str, pc: i64): ?lumen.Operand {
    parts := text.SplitOnce("=") else {
        return none
    }
    if parts.before != want {
        return none
    }
    k := KindOf(parts.after) else {
        return none
    }
    if k.kind == sem.OperandKind.RegRun {
        run := k.rest.SplitOnce(":") else {
            return none
        }
        first := run.before.ParseInt() else {
            return none
        }
        n := run.after.ParseInt() else {
            return none
        }
        return some(lumen.OpRegRun(Trunc[u32](first), Trunc[u32](n)))
    }
    v := k.rest.ParseInt() else {
        return none
    }
    if k.kind == sem.OperandKind.Jump {
        return some(lumen.Operand(kind: k.kind, val: v - pc, count: 0))
    }
    return some(lumen.Operand(kind: k.kind, val: v, count: 0))
}

// Parses a line of Disassemble (no newline) against the format names of the row its mnemonic names.
ParseLine(line: str): ?Line from line {
    head := line.SplitOnce(": ") else {
        return none
    }
    pc := head.before.ParseInt() else {
        return none
    }
    var mnemonic := head.after
    var rest := ""
    if sp := head.after.SplitOnce(" ") {
        mnemonic = sp.before
        rest = sp.after
    }
    var name := mnemonic
    var suffix := ""
    if dot := mnemonic.SplitOnce(".") {
        name = dot.before
        suffix = mnemonic[dot.before.Len()..]
    }
    zero := lumen.Operand(kind: sem.OperandKind.None, val: 0, count: 0)
    var out := Line(pc: pc, name: name, suffix: suffix, count: 0, operands: [zero, zero, zero, zero, zero])
    if rest.Len() == 0 {
        return some(out)
    }
    row := RowNamed(name) else {
        return none
    }
    var names := row.disasm_fmt.Split(", ")
    var texts := rest.Split(", ")
    for text in texts {
        want := names.Next() else {
            return none
        }
        if out.count == 5 {
            return none
        }
        out.operands[out.count] = ParseOperand(text, want, pc) else {
            return none
        }
        out.count += 1
    }
    return some(out)
}

// The row whose mnemonic is `name`.
RowNamed(name: str): ?sem.OperandRow {
    for row in rows.OpRows {
        if row.name == name {
            return some(row)
        }
    }
    return none
}

// Whether `line` reads back as `ins`: its offset, mnemonic, width and every operand.
SameAsDecoded(line: str, ins: &lumen.DecodedInstr): bool {
    got := ParseLine(line) else {
        return false
    }
    row := rows.RowOf(ops.OpCode(ins.op)) else {
        return false
    }
    if got.pc != i64(ins.pc) || got.name != row.name || got.suffix != WidthSuffix(ins.width) {
        return false
    }
    if got.count != int(ins.operand_count) {
        return false
    }
    for i in 0..got.count {
        a := got.operands[i]
        b := ins.operands[i]
        if a.kind != b.kind || a.val != b.val || a.count != b.count {
            return false
        }
    }
    return true
}

// The operands of `row` at width step `step` (0 narrow, 1 wide, 2 extra-wide): every operand distinct, the
// signed ones negative, so a swapped, truncated or mis-signed operand reads back different.
OperandsAt(row: &sem.OperandRow, step: int): [5]lumen.Operand {
    base: i64 = match step {
        0 { 3 }
        1 { 300 }
        _ { 70_000 }
    }
    zero := lumen.Operand(kind: sem.OperandKind.None, val: 0, count: 0)
    var out: [5]lumen.Operand = [zero, zero, zero, zero, zero]
    for i in 0..int(row.operand_count) {
        v := base + i64(i)
        k := row.operands[i]
        out[i] = match k {
            sem.OperandKind.RegRun { lumen.OpRegRun(Trunc[u32](v), Trunc[u32](i + 1)) }
            sem.OperandKind.Imm | sem.OperandKind.Jump { lumen.Operand(kind: k, val: -v, count: 0) }
            _ { lumen.Operand(kind: k, val: v, count: 0) }
        }
    }
    return out
}

test "disassembler: every opcode of the rows, at each width, prints a line that reads back as its operands (L-189)" (sys: &System) {
    a := sys.arena
    widths := [lumen.OperandWidth.Narrow, lumen.OperandWidth.Wide, lumen.OperandWidth.ExtraWide]
    var printed := 0
    for row in rows.OpRows {
        op := ops.OpFromCode(row.opcode).Must()
        for step in 0..3 {
            operands := OperandsAt(&row, step)
            var code := List[u8].New(a)
            width := lumen.EncodeInstruction(op, operands[0..int(row.operand_count)], mut code).Must()
            // An opcode with no operand is always narrow; any other takes the width its values need.
            Assert(row.operand_count == 0 || width == widths[step])
            ins := lumen.DecodeInstruction(code.Items(), 0).Must()
            var t := Text.New(a)
            var w := t.Writer()
            PrintInstr(mut w, &ins).Must()
            line := t.Done()
            if !SameAsDecoded(line, &ins) {
                sys.Print("{line}\n", (line)) else {}
                Assert(false)
            }
            // The line names the row's mnemonic and every name of its format, in order.
            Assert(line.Has(row.name))
            if row.operand_count > 0 {
                var names := row.disasm_fmt.Split(", ")
                for _ in 0..int(row.operand_count) {
                    Assert(line.Has(names.Next().Must()))
                }
            }
            printed += 1
        }
    }
    Assert(printed == 3 * rows.RowCount)
}

test "disassembler: every record the generator makes from its unit sources disassembles line for line" (sys: &System) {
    a := sys.arena
    var lines_total := 0
    for src in GenUnitSources {
        unit := prism.ParseScript(a, "t.js", src, prism.ParseOptions.Default()).Must()
        var g := GenRecords(a: a, recs: List[lumen.CodeRecord].New(a))
        _ = lumen.GenerateScript(a, &unit, mut g).Must()
        for j in 0..g.recs.Len() {
            rec := &g.recs.Items()[j]
            text := Disassemble(a, rec).Must()
            code := rec.code.Items()
            var lines := text.Lines()
            var pc: u32 = 0
            for int(pc) < code.Len() {
                ins := lumen.DecodeInstruction(code, pc).Must()
                Assert(SameAsDecoded(lines.Next().Must(), &ins))
                pc += ins.len
                lines_total += 1
            }
            Assert(lines.Next().IsNone())
        }
    }
    Assert(lines_total > 0)
}

// Whether Disassemble fails on a record whose code is `code`; none when the record cannot be built.
FailsOn(a: &Arena, code: []u8): ?bool {
    var cb := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 0)
    var rec := cb.Build() else {
        return none
    }
    for b in code {
        rec.code.Push(b) else {
            return none
        }
    }
    _ = Disassemble(a, &rec) else {
        return some(true)
    }
    return some(false)
}

test "disassembler: a code array that does not decode is an error, never a panic (G1)" (sys: &System) {
    a := sys.arena
    var cb := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 0)
    cb.SetRegisters(1, 1)
    _ = cb.Emit(ops.Op.Return, [lumen.OpReg(1)][..]).Must()
    rec := cb.Build().Must()
    Assert(Disassemble(a, &rec).Must() == "0: Return s=r1\n")
    // A double prefix, an opcode no row names, and a truncated operand.
    Assert(FailsOn(a, [lumen.PrefixWide, lumen.PrefixWide][..]).Must())
    Assert(FailsOn(a, [Trunc[u8](rows.RowCount)][..]).Must())
    Assert(FailsOn(a, [ops.OpCode(ops.Op.Return)][..]).Must())
}
