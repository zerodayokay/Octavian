// Why: statically typing closure cell registers and TDZ-capable cells prevents unchecked cell ops from
// corrupting non-cell values or exposing the hole.
//
// What: CellMap and Verifier cell-typing check helpers.
//
// How: derives the cell register bitmap from CodeRecord.names, restricts NewCell and local-cell
// opcodes to cell registers, and requires checked loads on TDZ-capable cells and captures.

import lumen
import spectrum.ops

// The cell registers of a record and which of them are TDZ-capable, one bit per unified register below the frame.
view struct CellMap {
    cell: List[u64]
    tdz: List[u64]
}

// An empty map in `a`.
CellMap.New(a: &Arena): CellMap {
    return CellMap(
        cell: List[u64].New(a),
        tdz: List[u64].New(a),
    )
}

// Loads the cell registers `rec`'s `names` declares below `frame`; an entry outside the frame is LV15's to reject.
CellMap.Build(mut self, rec: &lumen.CodeRecord, frame: i64): OutOfMemory!void {
    words := WordsFor(int(frame))
    try Refill(mut self.cell, words, 0)
    try Refill(mut self.tdz, words, 0)
    names := rec.names.Items()
    for i in 0..names.Len() {
        nm := names[i]
        if nm.place != lumen.NamePlace.Cell || i64(nm.index) >= frame {
            continue
        }
        SetBit(self.cell.ItemsMut(), int(nm.index))
        if rec.IsTdzName(i) {
            SetBit(self.tdz.ItemsMut(), int(nm.index))
        }
    }
}

// Whether register `reg`, inside the frame, holds a cell.
CellMap.IsCell(&self, reg: i64): bool {
    return HasBit(self.cell.Items(), int(reg))
}

// Whether register `reg`, inside the frame, holds a TDZ-capable binding's cell.
CellMap.IsTdz(&self, reg: i64): bool {
    return HasBit(self.tdz.Items(), int(reg))
}

// The operand index of the cell register of a local-cell opcode, or none for any other opcode.
CellOperand(op: ops.Op): ?int {
    match op {
        ops.Op.LdLocalCell { return some(1) }
        ops.Op.StLocalCell { return some(0) }
        ops.Op.LdLocalCellChecked { return some(1) }
        ops.Op.StLocalCellChecked { return some(0) }
        _ { return none }
    }
}

// The cell typing of Reg operand `i` (register `v`, inside the frame; `writes` from the row): a local-cell opcode's
// cell operand is a cell register, and an unchecked load reads no TDZ-capable one; any other write of a cell
// register, or NewCell's of a non-cell register, is rejected.
Verifier.CheckCellReg(mut self, ins: &lumen.DecodedInstr, i: int, v: i64, writes: bool): Rejected!void {
    is_cell := self.cells.IsCell(v)
    if at := CellOperand(ins.op) {
        if at == i {
            if !is_cell {
                try self.Reject(Rule.OperandTypes, ins.pc)
                return
            }
            if ins.op == ops.Op.LdLocalCell && self.cells.IsTdz(v) {
                try self.Reject(Rule.Tdz, ins.pc)
            }
            return
        }
    }
    if writes && is_cell != (ins.op == ops.Op.NewCell) {
        try self.Reject(Rule.OperandTypes, ins.pc)
    }
}

// LV14 for a capture operand: an unchecked LdCell reads no TDZ-capable capture (LV7 has checked its kind).
Verifier.CheckCellCapture(mut self, rec: &lumen.CodeRecord, ins: &lumen.DecodedInstr, v: i64): Rejected!void {
    if ins.op == ops.Op.LdCell && rec.IsTdzCapture(int(v)) {
        try self.Reject(Rule.Tdz, ins.pc)
    }
}
