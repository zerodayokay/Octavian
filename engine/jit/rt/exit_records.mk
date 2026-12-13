// Why: Deoptimization needs staged immutable bytecode and exit-descriptor metadata validated against the live code table.
// What: ExitRecords, StageExitRecords, and instruction-start, inline-frame, and pending-destination lookup helpers.
// How: Copies compiled descriptor bytes, constant tables, and verified Lumen code records into an arena and confirms every inlined call site and destination register against the bytecode bitmap.

import helios
import helios_ir
import layout
import oct_front.lumen
import oct_front.spectrum.ops
import oct_heap.trusted

struct ExitCodeRecord {
    fn_index: u32
    image: trusted.ImageRef
    arity: u16
    regs: u16
    code_bytes: int
    starts_at: int
}

/// Staged deoptimization metadata borrowed from its arena and the original live code table.
/// This binds the bytecode records, not an installed machine code object or native activation.
export view struct ExitRecords {
    table: &trusted.CodeTable
    stream: helios.ExitTable
    records: []ExitCodeRecord
    starts: List[u8]
    constants: []helios_ir.MachConst
    spill_words: u32
}

/// Copies a compile's descriptor bytes, constant table and ordered code records into the owner's arena.
/// Ordinal zero names the compiled function. Subsequent ordinals use the same order as the encoder.
/// Build with exclusive code-table authority and the matching compile's allocation.
export StageExitRecords(a: &Arena, scratch: &Arena, table: &trusted.CodeTable, fn_indices: []u32,
    bytes: []u8, constants: []helios_ir.MachConst, alloc: &helios_ir.MachAlloc): layout.CompileError!ExitRecords from a, table {
    if fn_indices.Len() == 0 || helios.ExitTable.Open(bytes).IsNone() {
        fail layout.CompileError.Verify()
    }
    spill_words := alloc.FrameSlots()
    last_slot := i64(helios_ir.SlotFirstSpill) + 1 - i64(spill_words)
    if last_slot * i64(layout.FrameWordBytes) < -0x8000_0000 {
        fail ExitLimit()
    }
    var exits := a.Slice[u8](bytes.Len()) else { fail ExitLimit() }
    exits.CopyFrom(bytes)
    stream := helios.ExitTable.Open(exits[..]) else { fail layout.CompileError.Verify() }
    var pool := a.Slice[helios_ir.MachConst](constants.Len()) else { fail ExitLimit() }
    pool.CopyFrom(constants)
    var records := a.Slice[ExitCodeRecord](fn_indices.Len()) else { fail ExitLimit() }
    var starts := List[u8].New(a)
    for i, index in fn_indices {
        img := table.States().Verified(index) else { fail layout.CompileError.Verify() }
        entry := ExitFunction(table, index) else { fail layout.CompileError.Verify() }
        rec := lumen.ReadImage(scratch, img.Bytes()) else err {
            match err {
                OutOfMemory { fail ExitLimit() }
                _ { fail layout.CompileError.Verify() }
            }
        }
        code := rec.code.Items()
        if rec.param_count != entry.Arity() || rec.reg_count != entry.Regs() || code.Len() == 0 || code.Len() > 0xFFFF_FFFF {
            fail layout.CompileError.Verify()
        }
        base := starts.Len()
        count := (code.Len() + 7) / 8
        if count > 0x7FFF_FFFF - base {
            fail ExitLimit()
        }
        starts.Resize(base + count, 0) else { fail ExitLimit() }
        var pc: u32 = 0
        for int(pc) < code.Len() {
            ins := lumen.DecodeInstruction(code, pc) else { fail layout.CompileError.Verify() }
            at := base + int(pc) / 8
            starts.ItemsMut()[at] |= u8(1) << (pc % 8)
            pc += ins.len
        }
        records[i] = ExitCodeRecord(fn_index: index, image: img.Ref(), arity: rec.param_count,
            regs: rec.reg_count, code_bytes: code.Len(), starts_at: base)
    }
    return ExitRecords(table: table, stream: stream, records: records[..], starts: starts, constants: pool[..],
        spill_words: spill_words)
}

ExitLimit(): layout.CompileError {
    return layout.CompileError(kind: layout.CompileErrorKind.Limit)
}

ExitFunction(table: &trusted.CodeTable, index: u32): ?trusted.CodeTableEntry {
    // The caller first resolves the exact live function state, so the committed check avoids a masked function read.
    if index >= table.CommittedLen() || index > layout.DescriptorIndexMask {
        return none
    }
    entry := table.GetFunction(index) else { return none }
    if entry.Kind() == trusted.CodeKindNative || entry.Kind() == trusted.CodeKindFnWasm {
        return none
    }
    return some(entry)
}

ExitRecords.IsExitStart(&self, r: &ExitCodeRecord, pc: u32): bool {
    return int(pc) < r.code_bytes && self.starts.Items()[r.starts_at + int(pc) / 8] & (u8(1) << (pc % 8)) != 0
}

// An instruction-start bit is meaningful only for the exact live verified image it was made from.
ExitRecords.ExitRecord(&self, ordinal: u32, pc: u32, pending: u32, suspended: bool): ?(record: ExitCodeRecord, inline_argc: u32) {
    if int(ordinal) >= self.records.Len() {
        return none
    }
    r := self.records[int(ordinal)]
    if !self.IsExitStart(&r, pc) {
        return none
    }
    img := self.table.States().Verified(r.fn_index) else { return none }
    entry := ExitFunction(self.table, r.fn_index) else { return none }
    if img.Ref().Addr() != r.image.Addr() || entry.Arity() != r.arity || entry.Regs() != r.regs {
        return none
    }
    var argc: u32 = 0
    if pending != helios_ir.NoReg {
        argc = self.ExitPending(&r, img.Bytes(), pc, pending, suspended) else { return none }
    }
    return some((record: r, inline_argc: argc))
}

// A pending result resumes after its verified bytecode and goes to that bytecode's one destination.
// For a still-running inlined call, only the two call forms accepted by InlinePass can suspend a caller.
ExitRecords.ExitPending(&self, r: &ExitCodeRecord, image: []u8, pc: u32, pending: u32, suspended: bool): ?u32 {
    if pc == 0 || image.Len() < lumen.ImageCodeOffset + r.code_bytes {
        return none
    }
    prev := self.PreviousExitStart(r, pc)
    code := image[lumen.ImageCodeOffset..lumen.ImageCodeOffset + r.code_bytes]
    ins := lumen.DecodeInstruction(code, prev) else { return none }
    if ins.len != pc - prev || (suspended && ins.op != ops.Op.Call && ins.op != ops.Op.CallUndefThis) {
        return none
    }
    row := ops.OpMetaOf(ins.op)
    if row.is_terminator {
        return none
    }
    // The only dynamic result of GetPending is the exception value.
    if ins.op == ops.Op.GetPending && !suspended && ins.operands[1].val == i64(pending) {
        return some(0)
    }
    for i in 0..int(ins.operand_count) {
        if row.write_mask == u8(1) << Trunc[u8](i) {
            // Verified write operands are registers.
            if ins.operands[i].val != i64(pending) {
                return none
            }
            return some(if suspended { ins.operands[if ins.op == ops.Op.Call { 3 } else { 2 }].count } else { u32(0) })
        }
    }
    return none
}

// The image and the resume offset were checked by ExitRecord. Cross at most one instruction.
ExitRecords.PreviousExitStart(&self, r: &ExitCodeRecord, pc: u32): u32 {
    var prev := pc - 1
    for prev > 0 && !self.IsExitStart(r, prev) { prev -= 1 }
    return prev
}
