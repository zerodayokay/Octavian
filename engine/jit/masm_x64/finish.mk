// Why: Implements `Enc.Finish` to relax branches, compute final label/relocation offsets, lay out the constant pool and jump tables, and apply all fixups.
// What: `Enc.Finish` and `Enc.Relocs`.
// How: Runs bounded branch relaxation (capping at `MaxRelaxRounds` to stay linear), sorts pool entries largest-first with deduplication, lays out jump tables, verifies all displacements fit before mutating buffers, and copies code at most once.

import layout

/// Finishes the code object. It fails with `CompileError.Internal`, and the encoder then
/// holds no code (`Bytes` is empty), when a failure was recorded (`Failure`), a `Lock` waits for its form, a label a
/// fixup, branch or jump table names is unbound, or a displacement does not fit its field; it checks all of that
/// before it writes a field, so no partially fixed-up code object is ever readable. On success `Bytes` is the code,
/// then the pool at the next 32-byte boundary, `CodeLen` the code's length, `LabelOffset` each label's final offset
/// and `Relocs` the relocation records at their final offsets; the encoder takes no more forms (`Fault.Finished`).
/// The relaxation passes are at most five, each O(items) (Enc.Relax); the code is copied at most once, and not at
/// all when no branch grew and no padding changed.
export Enc.Finish(mut self): layout.CompileError!void {
    if self.fault != Fault.None {
        // A second Finish leaves the finished code object as it is.
        fail layout.CompileError.Internal()
    }
    if self.lock_next || self.len > MaxCode {
        self.fault = Fault.BadForm
        fail layout.CompileError.Internal()
    }
    if !self.AllBound() {
        self.fault = Fault.Unresolved
        fail layout.CompileError.Internal()
    }
    if !self.Relax() {
        self.fault = Fault.OutOfMemory
        fail layout.CompileError.Internal()
    }
    n := self.sites.items.Len()
    code_end := self.len + self.sites.grow.Items()[n]
    // Checked before any offset is rewritten, so that every final offset fits the records' i32.
    if code_end > MaxCode {
        self.fault = Fault.BadForm
        fail layout.CompileError.Internal()
    }
    self.FinalLabels()
    self.FinalRelocs()
    total := self.PlacePool(code_end)
    if self.fault != Fault.None || total > MaxCode {
        self.Fail(Fault.BadForm)
        fail layout.CompileError.Internal()
    }
    if !FixupsFit(self.sites.fixups.Items(), self.sites.grow.Items(), self.sites.labels.Items()) {
        self.fault = Fault.Unresolved
        fail layout.CompileError.Internal()
    }
    if !self.Lay(code_end, total) {
        fail layout.CompileError.Internal()
    }
    self.sites.code_len = code_end
    self.len = total
    self.fault = Fault.Finished
}

/// The relocation records of the code: before `Finish`, at raw offsets; after it, at final ones, with an `Abs64`
/// record for each Abs64 pool entry; after any other failure, none. O(1).
export Enc.Relocs(&self): []Reloc {
    if self.fault != Fault.None && self.fault != Fault.Finished {
        return self.sites.relocs.Items()[0..0]
    }
    return self.sites.relocs.Items()
}

// Enc.AllBound is true when every code label that a fixup, a branch item or a jump table names is bound.
Enc.AllBound(&self): bool {
    labels := self.sites.labels.Items()
    for f in self.sites.fixups.Items() {
        if labels[Cast[int](f.label)].off == Unbound && labels[Cast[int](f.label)].kind == LabelKind.Code {
            return false
        }
    }
    for it in self.sites.items.Items() {
        if it.kind != ItemKind.Align && labels[Cast[int](it.label)].off == Unbound {
            return false
        }
    }
    for t in self.sites.targets.Items() {
        if labels[Cast[int](t)].off == Unbound {
            return false
        }
    }
    return true
}

// The relaxation rounds after which every branch still short is made long at once.
const MaxRelaxRounds: int = 4

// Enc.Relax runs bounded branch relaxation. Every branch item starts short; each round computes every item's
// final size and offset from the branches marked long so far, with each alignment's padding recomputed at its
// offset (2), then marks long each branch still short whose displacement does not fit rel8 (3), until a round marks
// none (4). The work list holds only the branches still short, so a long one is never looked at again. Every short
// branch is checked in every round, not only those spanning a grown one, because an alignment's padding moves code
// past it too. When it ends, every short branch fits at the final offsets, which the last round computed.
// OCT: Unbounded relaxation repeats until a pass marks nothing, at most one pass per branch: quadratic on a chain where each growth
// pushes one more branch out of reach (a compile-time quadratic blowup). After MaxRelaxRounds rounds
// every branch still short is made long and the sizes are computed once more: a long branch is always correct and
// no short one is left to check, so the rounds are at most MaxRelaxRounds + 1, each O(items), linear in the worst
// case; a branch so lengthened costs 3 or 4 bytes. False when the arena cannot hold the scratch arrays.
Enc.Relax(mut self): bool {
    n := self.sites.items.Len()
    self.sites.grow.Resize(n + 1, 0) else {
        return false
    }
    self.sites.work.Truncate(0)
    for k in 0..n {
        if self.sites.items.Items()[k].kind != ItemKind.Align {
            self.sites.work.Push(k) else {
                return false
            }
        }
    }
    self.sites.rounds = 0
    for {
        Sizes(self.sites.items.Items(), self.sites.grow.ItemsMut())
        self.sites.rounds += 1
        if self.sites.rounds > MaxRelaxRounds {
            // The sizes just computed have every remaining branch long (below), so none is left short.
            return true
        }
        keep := MarkLong(self.sites.items.ItemsMut(), self.sites.grow.Items(), self.sites.labels.Items(), self.sites.work.ItemsMut())
        if keep == self.sites.work.Len() {
            return true
        }
        self.sites.work.Truncate(keep)
        if self.sites.rounds == MaxRelaxRounds {
            for k in self.sites.work.Items() {
                self.sites.items.ItemsMut()[k].long = true
            }
        }
    }
}

// Sizes sets grow[k] to the bytes items 0..k-1 add to the code at their current marks, and grow[n] to the total.
Sizes(items: []Item, grow: mut []int) {
    var g := 0
    for k in 0..items.Len() {
        grow[k] = g
        g += FinalSize(&items[k], Cast[int](items[k].at) + g) - Cast[int](items[k].raw)
    }
    grow[items.Len()] = g
}

// FinalSize is the size of item it at final offset start: a branch's short or long form, or the padding an
// alignment needs there.
FinalSize(it: &Item, start: int): int {
    n := Cast[int](it.arg)
    return match it.kind {
        .Jmp { if it.long { JmpLongLen } else { ShortLen } }
        .Jcc { if it.long { JccLongLen } else { ShortLen } }
        .Align { (n - start % n) % n }
    }
}

// CodeFinal is the final offset of a bound code label before FinalLabels rewrites it: its raw offset plus the
// growth of the items before it.
CodeFinal(labels: []LabelRec, grow: []int, id: u32): int {
    r := labels[Cast[int](id)]
    return Cast[int](r.off) + grow[Cast[int](r.items)]
}

// MarkLong marks long each branch of the work list whose final displacement does not fit rel8, and compacts the
// list to the branches still short; it returns how many remain.
MarkLong(items: mut []Item, grow: []int, labels: []LabelRec, work: mut []int): int {
    var keep := 0
    for j in 0..work.Len() {
        k := work[j]
        end := Cast[int](items[k].at) + grow[k] + ShortLen
        d := CodeFinal(labels, grow, items[k].label) - end
        if d < -128 || d > 127 {
            items[k].long = true
        } else {
            work[keep] = k
            keep += 1
        }
    }
    return keep
}

// Enc.FinalLabels rewrites each bound code label's offset to its final one.
Enc.FinalLabels(mut self) {
    grow := self.sites.grow.Items()
    for i in 0..self.sites.labels.Len() {
        r := self.sites.labels.Items()[i]
        if r.kind == LabelKind.Code && r.off != Unbound {
            self.sites.labels.ItemsMut()[i].off = r.off + Trunc[i32](grow[Cast[int](r.items)])
        }
    }
}

// Enc.FinalRelocs rewrites each relocation's site to its final offset.
Enc.FinalRelocs(mut self) {
    grow := self.sites.grow.Items()
    for i in 0..self.sites.relocs.Len() {
        k := Cast[int](self.sites.reloc_items.Items()[i])
        self.sites.relocs.ItemsMut()[i].at += Trunc[u32](grow[k])
    }
}

// AlignUp rounds x up to a multiple of n.
AlignUp(x: int, n: int): int {
    return (x + n - 1) / n * n
}

// EntryBefore orders pool entries largest first, so that each is aligned to its size from a 32-byte start, and
// equal ones next to each other.
EntryBefore(a: &PoolEntry, b: &PoolEntry): bool {
    if a.size != b.size {
        return a.size > b.size
    }
    if a.tag != b.tag {
        return u8(a.tag) < u8(b.tag)
    }
    for i in 0..4 {
        if a.bits[i] != b.bits[i] {
            return a.bits[i] < b.bits[i]
        }
    }
    return false
}

// SameEntry is true when a and b hold the same bytes, or are the same Abs64 entry.
SameEntry(a: &PoolEntry, b: &PoolEntry): bool {
    return a.size == b.size && a.tag == b.tag && a.bits[0] == b.bits[0] && a.bits[1] == b.bits[1] && a.bits[2] == b.bits[2] && a.bits[3] == b.bits[3]
}

// Enc.PlacePool gives every pool and jump-table label its final offset after the code: the pool at
// the first 32-byte boundary at or after code_end, entries sorted largest first with equal ones sharing a slot, then
// the jump tables; it records an Abs64 relocation for each Abs64 slot, and returns the code object's size.
Enc.PlacePool(mut self, code_end: int): int {
    if self.sites.consts.Len() == 0 && self.sites.tables.Len() == 0 {
        return code_end
    }
    var off := AlignUp(code_end, PoolAlign)
    self.sites.consts.ItemsMut().Sort(EntryBefore)
    for i in 0..self.sites.consts.Len() {
        e := self.sites.consts.Items()[i]
        if i > 0 && SameEntry(&self.sites.consts.Items()[i - 1], &e) {
            prev := self.sites.consts.Items()[i - 1].label
            self.sites.labels.ItemsMut()[Cast[int](e.label)].off = self.sites.labels.Items()[Cast[int](prev)].off
            continue
        }
        self.sites.labels.ItemsMut()[Cast[int](e.label)].off = Trunc[i32](off)
        if e.tag != EntryTag.Bits {
            k := if e.tag == EntryTag.AbsRecord { RelocKind.Abs64Record } else { RelocKind.Abs64Cluster }
            self.sites.relocs.Push(Reloc(kind: k, at: Trunc[u32](off), arg: Trunc[u32](e.bits[0]), aux: 0)) else {
                self.fault = Fault.OutOfMemory
            }
        }
        off += Cast[int](e.size)
    }
    for t in self.sites.tables.Items() {
        self.sites.labels.ItemsMut()[Cast[int](t.label)].off = Trunc[i32](off)
        off += 4 * Cast[int](t.n)
    }
    return off
}

// FixupsFit is true when every fixup's displacement fits its field at the final offsets: -128..127 for rel8,
// 32 bits for the rest.
FixupsFit(fixups: []Fixup, grow: []int, labels: []LabelRec): bool {
    for f in fixups {
        d := FixupDisp(&f, grow, labels)
        if f.width == 1 && (d < -128 || d > 127) {
            return false
        }
        if d < Cast[int](Rel32Min) || d > Cast[int](Rel32Max) {
            return false
        }
    }
    return true
}

// FixupDisp is fixup f's displacement at the final offsets: the target's offset plus the addend, minus the end of
// the field's instruction.
FixupDisp(f: &Fixup, grow: []int, labels: []LabelRec): int {
    at := Cast[int](f.at) + grow[Cast[int](f.items)]
    end := at + Cast[int](f.width) + Cast[int](f.tail)
    return Cast[int](labels[Cast[int](f.label)].off) + Cast[int](f.addend) - end
}

// The records Finish writes from, borrowed together.
view struct Plan {
    items: []Item
    grow: []int
    labels: []LabelRec
    fixups: []Fixup
    consts: []PoolEntry
    tables: []JumpTable
    targets: []u32
}

// Enc.Lay writes the code object: in place in the code buffer when no item changed size, else one copy into `out`
// with every item at its final offset (WriteCode writes the rest). False, with `OutOfMemory` recorded, when the
// arena cannot hold the code object.
Enc.Lay(mut self, code_end: int, total: int): bool {
    moved := Changed(self.sites.grow.Items())
    if moved {
        // No bulk append on arena List, so copy into pre-zeroed room.
        self.sites.out.Resize(total, 0) else {
            self.fault = Fault.OutOfMemory
            return false
        }
        self.sites.moved = true
    } else if total > self.buf.Len() && !self.Grow(total) {
        return false
    }
    p := Plan(
        items: self.sites.items.Items(),
        grow: self.sites.grow.Items(),
        labels: self.sites.labels.Items(),
        fixups: self.sites.fixups.Items(),
        consts: self.sites.consts.Items(),
        tables: self.sites.tables.Items(),
        targets: self.sites.targets.Items(),
    )
    if moved {
        CopyCode(mut self.sites.out.ItemsMut()[0..total], self.buf.Items()[0..self.len], &p)
        WriteCode(mut self.sites.out.ItemsMut()[0..total], &p, code_end)
    } else {
        WriteCode(mut self.buf.ItemsMut()[0..total], &p, code_end)
    }
    return true
}

// WriteCode writes into the laid-out code object out each branch item's final form and each alignment's padding,
// the int3 fill from the code's end to the pool (a fall-through traps), the pool, the jump tables and every fixup.
WriteCode(out: mut []u8, p: &Plan, code_end: int) {
    WriteItems(out, p)
    // A code object with a pool is at least as long as the pool's start (PlacePool); one without ends at the code.
    if out.Len() > code_end {
        for i in code_end..AlignUp(code_end, PoolAlign) {
            out[i] = 0xCC
        }
    }
    WritePool(out, p)
    for f in p.fixups {
        at := Cast[int](f.at) + p.grow[Cast[int](f.items)]
        LeInto(mut out[at..at + Cast[int](f.width)], FixupDisp(&f, p.grow, p.labels))
    }
}

// Changed is true when some item's size differs from its raw size: some grow[k + 1] differs from grow[k].
Changed(grow: []int): bool {
    for k in 1..grow.Len() {
        if grow[k] != grow[k - 1] {
            return true
        }
    }
    return false
}
// CopyCode copies the raw code into out, each run between two items shifted by the growth of the items before it.
// The items' own bytes are WriteItems'.
CopyCode(out: mut []u8, raw: []u8, p: &Plan) {
    var src := 0
    for k in 0..p.items.Len() {
        at := Cast[int](p.items[k].at)
        (mut out[src + p.grow[k]..at + p.grow[k]]).CopyFrom(raw[src..at])
        src = at + Cast[int](p.items[k].raw)
    }
    g := p.grow[p.items.Len()]
    (mut out[src + g..raw.Len() + g]).CopyFrom(raw[src..raw.Len()])
}

// WriteItems writes each item at its final offset in out: a branch's short or long form with its displacement
// from the end of the instruction, or an alignment's nops.
WriteItems(out: mut []u8, p: &Plan) {
    for k in 0..p.items.Len() {
        it := p.items[k]
        start := Cast[int](it.at) + p.grow[k]
        size := p.grow[k + 1] - p.grow[k] + Cast[int](it.raw)
        if it.kind == ItemKind.Align {
            NopFill(mut out[start..start + size])
            continue
        }
        d := Cast[int](p.labels[Cast[int](it.label)].off) - (start + size)
        if !it.long {
            out[start] = if it.kind == ItemKind.Jmp { OpJmp8 } else { OpJcc8 + it.arg }
            out[start + 1] = Trunc[u8](d)
        } else if it.kind == ItemKind.Jmp {
            out[start] = OpJmp32
            LeInto(mut out[start + 1..start + 5], d)
        } else {
            out[start] = 0x0F
            out[start + 1] = OpJcc32 + it.arg
            LeInto(mut out[start + 2..start + 6], d)
        }
    }
}

// NopFill fills dst with the fewest nops (the sequences of Enc.Nop).
NopFill(dst: mut []u8) {
    var at := 0
    for at < dst.Len() {
        k := if dst.Len() - at > MaxNop { MaxNop } else { dst.Len() - at }
        (mut dst[at..at + k]).CopyFrom(NopSeqs[k - 1][0..k])
        at += k
    }
}

// WritePool writes the pool entries (an Abs64 entry stays zero until `Relocate`) and each jump table's entries: the
// target's offset from the table's start, 4 bytes each.
WritePool(out: mut []u8, p: &Plan) {
    for e in p.consts {
        at := Cast[int](p.labels[Cast[int](e.label)].off)
        if e.tag == EntryTag.Bits {
            for i in 0..Cast[int](e.size) {
                out[at + i] = Trunc[u8](e.bits[i / 8] >> Cast[u64](i % 8 * 8))
            }
        }
    }
    for t in p.tables {
        base := Cast[int](p.labels[Cast[int](t.label)].off)
        for i in 0..Cast[int](t.n) {
            target := Cast[int](p.labels[Cast[int](p.targets[Cast[int](t.first) + i])].off)
            LeInto(mut out[base + 4 * i..base + 4 * i + 4], target - base)
        }
    }
}

// LeInto writes the low bytes of v into dst, little-endian, as many as dst holds.
LeInto(dst: mut []u8, v: int) {
    u := Trunc[u64](v)
    for i in 0..dst.Len() {
        dst[i] = Trunc[u8](u >> Cast[u64](i * 8))
    }
}
