// Why: Provides constant-pool entries, trusted-address `Abs64` pool slots, jump tables, and bounds-checked switch dispatch on `Enc`.
// What: `Enc.Const64`, `Enc.Const128`, `Enc.Const256`, `Enc.Abs64`, `Enc.JumpTable`, and `Enc.Switch`.
// How: Places deduplicated pool entries largest-first on a 32-byte boundary followed by 4-byte relative jump tables, and guards `Switch` with a full 64-bit unsigned bounds check.

enum EntryTag: u8 {
    Bits
    AbsRecord
    AbsCluster
}

// One pool entry: `size` bytes (8, 16 or 32) of `bits`, little-endian, or the table id of an Abs64 entry in bits[0];
// `label` is its label.
struct PoolEntry {
    bits: [4]u64
    size: u8
    tag: EntryTag
    label: u32
}

// One jump table: its label and its n targets, targets[first..first + n] of `Sites.targets`.
struct JumpTable {
    label: u32
    first: i32
    n: i32
}

// The pool's alignment after the code.
const PoolAlign: int = 32

/// A pool constant of 8 bytes, v, to load by `Mem.Rip` (a double for `movsd`, a NaN-boxed constant used in a
/// loop). Entries of equal size and bits share one slot. Amortized O(1).
export Enc.Const64(mut self, v: u64): Label {
    return self.AddEntry([v, 0, 0, 0], 8, EntryTag.Bits)
}

/// A pool constant of 16 bytes, lo then hi (a mask or shuffle constant for vector code).
export Enc.Const128(mut self, lo: u64, hi: u64): Label {
    return self.AddEntry([lo, hi, 0, 0], 16, EntryTag.Bits)
}

/// A pool constant of 32 bytes, v[0] first (an AVX2 constant).
export Enc.Const256(mut self, v: [4]u64): Label {
    return self.AddEntry(v, 32, EntryTag.Bits)
}

/// An 8-byte pool entry installation fills with the address of trusted-space table `table`: kind
/// `Abs64Record` for a table of the code's own code record, `Abs64Cluster` for a cluster-wide one. One entry per kind
/// and table, never merged with a constant; any other kind is `BadForm`. Load it by `Mem.Rip`.
export Enc.Abs64(mut self, k: RelocKind, table: u32): Label {
    if k != RelocKind.Abs64Record && k != RelocKind.Abs64Cluster {
        self.Fail(Fault.BadForm)
    }
    tag := if k == RelocKind.Abs64Record { EntryTag.AbsRecord } else { EntryTag.AbsCluster }
    return self.AddEntry([u64(table), 0, 0, 0], 8, tag)
}

// Enc.AddEntry appends a pool entry and its label.
Enc.AddEntry(mut self, bits: [4]u64, size: u8, tag: EntryTag): Label {
    l := self.AddLabel(LabelRec(off: 0, items: 0, kind: LabelKind.Pool))
    if self.fault == Fault.None {
        self.sites.consts.Push(PoolEntry(bits: bits, size: size, tag: tag, label: l.id)) else {
            self.fault = Fault.OutOfMemory
        }
    }
    return l
}

/// A jump table of targets, in order: 4-byte offsets of each target from the table's start, placed
/// after the pool. Every target must be a code label bound by `Finish`; an empty table, or a target that is not a
/// code label or whose id is past this encoder's table, is `BadForm`. O(targets).
export Enc.JumpTable(mut self, targets: []Label): Label {
    if targets.Len() == 0 || targets.Len() > MaxCode {
        self.Fail(Fault.BadForm)
    }
    for t in targets {
        _ = self.IsCode(t)
    }
    first := self.sites.targets.Len()
    l := self.AddLabel(LabelRec(off: 0, items: 0, kind: LabelKind.Table))
    if self.fault != Fault.None {
        return l
    }
    for t in targets {
        self.sites.targets.Push(t.id) else {
            self.fault = Fault.OutOfMemory
            return l
        }
    }
    self.sites.tables.Push(JumpTable(label: l.id, first: Trunc[i32](first), n: Trunc[i32](targets.Len()))) else {
        self.fault = Fault.OutOfMemory
    }
    return l
}

/// Jump-table dispatch over targets: `cmp index, n; jae fallback; lea base, [rip + table];
/// movsxd t, [base + index*4]; add t, base; jmp t`. The bounds check compares all 64 bits of index unsigned, so an
/// index with any high bit set takes `fallback` too, and the table read stays inside the table. base and t are
/// scratch registers; base must differ from index and t from base (`BadForm`); t may be index. More than 2^31 - 1
/// targets is `BadForm`. Returns the table's label.
export Enc.Switch(mut self, index: Gpr, base: Gpr, t: Gpr, targets: []Label, fallback: Label): Label {
    if base == index || t == base || targets.Len() > 0x7FFF_FFFF {
        self.Fail(Fault.BadForm)
        return Label(id: Trunc[u32](self.sites.labels.Len()))
    }
    // Check both scratch registers before the dispatch adds a table or emits its bounds check.
    if !self.Writes(base) || !self.Writes(t) {
        return Label(id: Trunc[u32](self.sites.labels.Len()))
    }
    table := self.JumpTable(targets)
    self.AluRI(AluOp.Cmp, Width.W64, index, Trunc[i32](targets.Len()))
    self.Jcc(Cond.Ae, fallback)
    self.Lea(Width.W64, base, Mem.Rip(table))
    self.MovsxdRM(t, Mem.Indexed(base, index, Scale.S4, NoDisp))
    self.AluRR(AluOp.Add, Width.W64, t, base)
    self.JmpR(t)
    return table
}
