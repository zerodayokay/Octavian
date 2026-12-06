// Why: Translates verified Lumen instruction operands into Glint frame cell offsets and resolved branch labels.
// What: `DrvCell` and `DrvOperands`.
// How: Maps Lumen register numbers (`0` for `this`, `1+` for args/locals) to byte offsets from `rbx` and resolves relative jump offsets against preallocated bytecode-boundary labels and innermost exception sentinels.

import layout
import oct_front.lumen
import oct_front.spectrum.sem
import masm

// A Lumen register number is 0 for "this", then 1 for the first argument.
DrvCell(reg: i64): i32 {
    return Trunc[i32](i64(layout.LumenThis) + reg * i64(layout.LumenCellBytes))
}

// Decodes Spectrum's positional operands. A verified relative offset is from its instruction's pc.
DrvOperands(instr: &lumen.DecodedInstr, labels: []?masm.Label, sentinel: masm.Label): layout.CompileError!masm.Operands {
    var out := masm.Operands.New(instr.pc, sentinel)
    for i in 0..int(instr.operand_count) {
        operand := instr.operands[i]
        match operand.kind {
            sem.OperandKind.Reg { out.cell[i] = DrvCell(operand.val) }
            sem.OperandKind.RegRun {
                out.cell[i] = DrvCell(operand.val)
                out.imm[i] = i64(operand.count)
            }
            sem.OperandKind.Jump {
                pc := i64(instr.pc) + operand.val
                if pc < 0 || pc >= i64(labels.Len()) {
                    fail layout.CompileError.Verify()
                }
                target := labels[int(pc)] else {
                    fail layout.CompileError.Verify()
                }
                out.target[i] = target
            }
            sem.OperandKind.Slot {
                out.imm[i] = operand.val
                out.ic_site = some(Trunc[u32](operand.val))
            }
            _ { out.imm[i] = operand.val }
        }
    }
    return out
}
