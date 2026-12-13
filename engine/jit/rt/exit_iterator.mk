// An iterator bytecode can write more than the single pending register
// encoded in a lazy exit. Reconstruct those writes from the exact verified
// operation and its saved return word, before changing a single VM cell.
// In particular, never repeat a next getter, IteratorNext or user callback.

import helios
import helios_ir
import oct_front.lumen
import oct_front.spectrum.ops
import oct_heap.cage
import oct_heap.stack
import oct_heap.word
import oct_object.closure
import oct_object.string

struct IteratorWrites {
    pair: bool
    reg: u32
    done_reg: u32
    value: word.Value
    next: word.Value
    done: word.Value
}

const NoIteratorWrites: IteratorWrites = IteratorWrites(pair: false, reg: 0, done_reg: 0, value: word.Undefined, next: word.Undefined, done: word.Undefined)

ExitRecords.IteratorResult(&self, d: &helios.ExitDesc, saved: &ExitSavedWords, cells: ?string.Cells): ?IteratorWrites {
    if !d.has_result { return some(NoIteratorWrites) }
    var frames := self.stream.Frames(d)
    for i in 0..d.nframes {
        f := frames.Next() else { return none }
        if i + 1 < d.nframes {
            for _ in 0..helios_ir.FsRegs + int(f.nregs) {
                _ = frames.Recipe() else { return none }
            }
            continue
        }
        // ExitRecord already checked the frame, bytecode boundary and
        // destination. Only the innermost frame owns the pending value.
        rec := self.records[int(f.code)]
        img := self.table.States().Verified(rec.fn_index) else { return none }
        code := img.Bytes()[lumen.ImageCodeOffset..lumen.ImageCodeOffset + rec.code_bytes]
        prev := self.PreviousExitStart(&rec, f.offset)
        ins := lumen.DecodeInstruction(code, prev) else { return none }
        if ins.op == ops.Op.GetIterator {
            cl := cells else { return none }
            pair := self.ExitValue(saved, d.result) else { return none }
            if !ExitObject(pair) || f.pending +% 2 > f.nregs { return none }
            r := cl.bt.ReadCell(cl.c, word.RefIndex(pair), closure.CaptureListBytes(2)) else { return none }
            if r.U32(cage.OffShapeId) != closure.CaptureListLayout || r.U32(closure.OffCaptureListCount) != 2 {
                return none
            }
            pair_writes := IteratorWrites(
                pair: true, reg: f.pending,
                value: r.Value(closure.CaptureListBytes(0)),
                next: r.Value(closure.CaptureListBytes(1)),
                done_reg: f.pending +% 2, done: word.False,
            )
            if !ExitObject(pair_writes.value) || !ExitTagged(pair_writes.next) { return none }
            return some(pair_writes)
        }
        if ins.op == ops.Op.IterNext {
            result := self.ExitValue(saved, d.result) else { return none }
            done_reg := Trunc[u32](ins.operands[1].val) +% 2
            if done_reg > f.nregs || done_reg == f.pending { return none }
            done := result == word.Hole
            value := if done { word.Undefined } else { result }
            return some(IteratorWrites(pair: false, reg: f.pending, value: value, next: word.Undefined, done_reg: done_reg, done: word.BoxBool(done)))
        }
    }
    return some(NoIteratorWrites)
}

IteratorWrites.Restore(&self, vs: mut stack.VmStack, fp: u64) {
    vs.WriteReg(fp, self.reg, self.value)
    if self.pair {
        vs.WriteReg(fp, self.reg +% 1, self.next)
    }
    vs.WriteReg(fp, self.done_reg, self.done)
}
