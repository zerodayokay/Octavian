// Why: A remembered array often holds thousands of copies of one object.
// What: Forward the payload of a large reference or tagged elements store.
// How: Check the cell once and rewrite contiguous equal slots together. Keep
// one remembered edge per dirty card and every evacuation record.

import barrier
import cage
import trusted
import word

const SlotsPerCard: u64 = barrier.CardLineBytes / cage.CellHeaderBytes
const CompressedBytes: u64 = 4

// The read of a known slot is bounded by the same validated view as the
// surrounding scan. The scan holds the heap paused until it patches the run.
ReadStoreWord(reader: &trusted.CellReader, off: u64, compressed: bool): word.Value {
    return if compressed { u64(reader.U32(off)) } else { reader.Value(off) }
}

// ScanRange handles weak tables before this point and requires no trailing
// inline slots. Let the normal visitor process any traced header words.
// Like CellPlan.VarFields, include a field iff its first byte is in the
// requested interval. In particular, never round the last card into padding.
FieldForwarder.ScanStore(mut self, hdr: &trusted.CellReader, plan: &CellPlan, from: u64, to: u64) {
    start := plan.header +% u64(plan.fixed) *% cage.CellHeaderBytes
    if from < start {
        plan.Fields(from, if to < start { to } else { start }, mut *self)
    }
    if to <= start { return }
    cell := hdr.Resize(plan.bytes) else {
        self.cp.Corrupt()
        return
    }
    compressed := plan.var_kind == trusted.VarRef32
    width := if compressed { CompressedBytes } else { cage.CellHeaderBytes }
    limit := start +% u64(plan.var_count) *% width
    if from >= limit { return }
    end := if to < limit { to } else { limit }
    var at := if from > start { start +% ((from - start +% width -% 1) / width) *% width } else { start }
    if at >= end { return }
    self.cp.stats.traced = self.cp.stats.traced +% ((end - at +% width -% 1) / width)
    // A private store needs one remembered edge per dirty card. Rebuild
    // scans the entire card even if it contains different survivors. Keep
    // public and mixed holders on the per-field visibility checks.
    private_store := self.cp.bt.LoadState(cage.Cage.BlockIndex(self.idx)) == trusted.BlockStateOldPrivate &&
        (self.cp.agent_cx.stress & barrier.StressBarrierSlow) == 0
    var covered: u64 = 0
    for at < end {
        off := at
        at = at +% width
        raw := ReadStoreWord(&cell, off, compressed)
        if compressed {
            if raw == 0 { continue }
        } else if !word.IsReference(raw) {
            continue
        }
        target := if compressed { Trunc[u32](raw) } else { word.RefIndex(raw) }
        shortcuts := self.cp.stats.thin_shortcuts
        next := self.cp.Forward(target)
        // An old cell's forwarding address is stable for the pause. A
        // thin string can traverse several links. Account for those per
        // edge as in the ordinary visitor.
        if self.cp.stats.thin_shortcuts == shortcuts {
            for at < end {
                other := ReadStoreWord(&cell, at, compressed)
                if other != raw { break }
                at = at +% width
            }
        }
        if next != target {
            count := Trunc[u32]((at - off) / width)
            ok := if compressed {
                self.cp.bt.FillRaw32Slots(self.cp.c, self.idx, self.bytes, off, count, next)
            } else {
                self.cp.bt.FillRawSlots(self.cp.c, self.idx, self.bytes, off, count, WithIndex(raw, next))
            }
            if !ok {
                self.cp.Corrupt()
                return
            }
        }
        if self.cp.slots.on && (self.cp.bt.LoadStateFlags(cage.Cage.BlockIndex(next)).flags &
            trusted.BlockFlagEvacCandidate) != 0 {
            var pos := off
            for pos < at {
                self.NoteCandidate(pos, next)
                pos = pos +% width
            }
        }
        if at > covered && self.cp.InToSpace(next) {
            var pos := if off < covered { covered } else { off }
            for pos < at {
                self.NoteYoung(if compressed { pos | barrier.BarrierFlagRef32 } else { pos }, next)
                if private_store {
                    covered = if self.bytes <= barrier.CardedStoreMin {
                        self.bytes
                    } else {
                        (pos / barrier.CardLineBytes +% 1) *% barrier.CardLineBytes
                    }
                    pos = covered
                } else {
                    pos = pos +% width
                }
            }
        }
    }
}
