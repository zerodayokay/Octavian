// Why: Manages dense arena-backed label, fixup, and relaxable-item tables for `Enc`.
// What: `Label`, `Enc.NewLabel`, `Enc.Bind`, `Enc.Align`, `Enc.LabelOffset`, and `Enc.CodeLen`.
// How: Stores raw offsets and preceding item counts in flat `Sites` lists so `Finish` can resolve all fixups and alignments in one pass without per-label linked lists.

/// A position a branch, a RIP-relative operand or a jump table names: an index into its encoder's label table.
/// A code label comes from `Enc.NewLabel`; a pool constant's and a jump table's from
/// `Enc.Const64` and its kin and `Enc.JumpTable` (pool.mk).
export struct Label {
    /// The index in the label table of the encoder that made it.
    export id: u32
}

// What a label names.
enum LabelKind: u8 {
    Code
    Pool
    Table
}

// The offset of a code label not yet bound.
const Unbound: i32 = -1

// One label. A code label holds its raw offset (Unbound until `Bind`) and the number of items before it; a pool or
// table label's `off` is 0 until `Finish` places its entry (its entry names it, PoolEntry.label, JumpTable.label).
// `Finish` rewrites `off` to every label's final offset.
struct LabelRec {
    off: i32
    items: i32
    kind: LabelKind
}

// A displacement field that `Finish` fills with the target's final offset plus `addend`, minus the final end of the
// field's instruction, which is `tail` bytes after the field (an immediate after a RIP-relative disp32).
struct Fixup {
    at: i32
    items: i32
    label: u32
    addend: i32
    width: u8
    tail: u8
}

// The kinds of item.
enum ItemKind: u8 {
    Jmp
    Jcc
    Align
}

// A size-changing item at raw offset `at`: a branch emitted in its short form (2 bytes), made long by `Finish` only
// when its displacement does not fit rel8, or an alignment directive, whose nop padding `Finish` recomputes. `arg`
// is a jcc's condition or the alignment; `raw` is the size as emitted.
struct Item {
    at: i32
    label: u32
    kind: ItemKind
    arg: u8
    raw: u8
    long: bool
}

// The encoder's records beyond the code bytes; every list allocates nothing until its first element.
view struct Sites {
    labels: List[LabelRec]
    fixups: List[Fixup]
    items: List[Item]
    consts: List[PoolEntry]
    tables: List[JumpTable]
    targets: List[u32]
    relocs: List[Reloc]
    // The items before each relocation's site, stored parallel to `relocs` to keep `Reloc` compact.
    reloc_items: List[i32]
    // Finish's scratch: the growth before each item, the branches still short, and the moved code object.
    grow: List[int]
    work: List[int]
    out: List[u8]
    // True once Finish has built the code object in `out` rather than in the code buffer.
    moved: bool
    // The finished code's length before the pool.
    code_len: int
    // The relaxation rounds the last Finish ran (Enc.Relax).
    rounds: int
}

// Empty records. O(1).
Sites.New(a: &Arena): Sites {
    return Sites(
        labels: List[LabelRec].New(a),
        fixups: List[Fixup].New(a),
        items: List[Item].New(a),
        consts: List[PoolEntry].New(a),
        tables: List[JumpTable].New(a),
        targets: List[u32].New(a),
        relocs: List[Reloc].New(a),
        reloc_items: List[i32].New(a),
        grow: List[int].New(a),
        work: List[int].New(a),
        out: List[u8].New(a),
        moved: false,
        code_len: 0,
        rounds: 0,
    )
}

// The longest code object the encoder builds, so that every offset and displacement sum fits an i32 (a code
// object lies in one 64 KiB chunk; this bound keeps the offset arithmetic exact).
const MaxCode: int = 1 << 30

/// A new unbound code label. Amortized O(1); allocates from the arena. When the arena is full it records
/// `OutOfMemory` (sticky), and the label it returns names nothing.
export Enc.NewLabel(mut self): Label {
    return self.AddLabel(LabelRec(off: Unbound, items: 0, kind: LabelKind.Code))
}

// Enc.AddLabel appends r to the label table and returns its label.
Enc.AddLabel(mut self, r: LabelRec): Label {
    id := Trunc[u32](self.sites.labels.Len())
    if self.fault != Fault.None {
        // Nothing is emitted after a failure, so no form will use the label; it names nothing.
        return Label(id: id)
    }
    self.sites.labels.Push(r) else {
        self.Fail(Fault.OutOfMemory)
    }
    return Label(id: id)
}

// Enc.Kind is the kind of label l, or none, with `BadForm` recorded, when its id is past this encoder's table. A
// `Label` names no encoder, so an id in range that another encoder made is not detected here.
Enc.Kind(mut self, l: Label): ?LabelKind {
    if Cast[int](l.id) >= self.sites.labels.Len() {
        self.Fail(Fault.BadForm)
        return none
    }
    return some(self.sites.labels.Items()[Cast[int](l.id)].kind)
}

// Enc.IsCode is true when l is a code label of this encoder, else false with `BadForm` recorded.
Enc.IsCode(mut self, l: Label): bool {
    k := self.Kind(l) else {
        return false
    }
    if k != LabelKind.Code {
        self.Fail(Fault.BadForm)
        return false
    }
    return true
}

// Enc.Mark refuses a position-only directive (`Bind`, `Align`) after a failure or before the form a pending `Lock`
// waits for, where the prefix would become an instruction of its own.
Enc.Mark(mut self): bool {
    if self.fault != Fault.None {
        return false
    }
    if self.lock_next {
        self.fault = Fault.BadForm
        return false
    }
    return true
}

/// Binds code label l to the current offset. A label bound twice, a pool or jump-table label, a
/// label id past this encoder's table, or a pending `Lock` is `BadForm`. O(1).
export Enc.Bind(mut self, l: Label) {
    if !self.Mark() || !self.IsCode(l) {
        return
    }
    i := Cast[int](l.id)
    if self.sites.labels.Items()[i].off != Unbound {
        self.fault = Fault.BadForm
        return
    }
    self.sites.labels.ItemsMut()[i].off = Trunc[i32](self.len)
    self.sites.labels.ItemsMut()[i].items = Trunc[i32](self.sites.items.Len())
}

/// Pads with nops to the next multiple of n bytes, n a power of two from 1 to 64 (e.g., a hot loop's header).
/// `Finish` recomputes the padding when code before it moves. Any other n, or a pending `Lock`, is `BadForm`.
/// O(n) bytes; one item.
export Enc.Align(mut self, n: int) {
    if !self.Mark() {
        return
    }
    if n < 1 || n > 64 || (n & (n - 1)) != 0 {
        self.fault = Fault.BadForm
        return
    }
    at := self.len
    pad := (n - at % n) % n
    self.Nop(pad)
    self.AddItem(Item(at: Trunc[i32](at), label: 0, kind: ItemKind.Align, arg: Trunc[u8](n), raw: Trunc[u8](pad), long: false))
}

// Enc.AddItem records item it unless a failure is recorded.
Enc.AddItem(mut self, it: Item) {
    if self.fault != Fault.None {
        return
    }
    self.sites.items.Push(it) else {
        self.fault = Fault.OutOfMemory
    }
}

// Enc.AddFixup records a fixup of the field of `width` bytes that ends `tail` bytes before the end of the form just
// emitted, unless a failure is recorded (the form then emitted nothing).
Enc.AddFixup(mut self, l: Label, width: u8, tail: u8, addend: i32) {
    if self.fault != Fault.None {
        return
    }
    at := self.len - Cast[int](tail) - Cast[int](width)
    f := Fixup(at: Trunc[i32](at), items: Trunc[i32](self.sites.items.Len()), label: l.id, addend: addend, width: width, tail: tail)
    self.sites.fixups.Push(f) else {
        self.fault = Fault.OutOfMemory
    }
}

/// The final offset of label l after a successful `Finish` (a code label's, a pool constant's or a jump table's),
/// or none: before `Finish`, for a label of another encoder, or for a code label never bound. O(1).
export Enc.LabelOffset(&self, l: Label): ?int {
    i := Cast[int](l.id)
    if self.fault != Fault.Finished || i >= self.sites.labels.Len() {
        return none
    }
    off := self.sites.labels.Items()[i].off
    if off < 0 {
        return none
    }
    return some(Cast[int](off))
}

/// The length of the finished code before its pool, after a successful `Finish`; before it, the bytes emitted so
/// far. O(1).
export Enc.CodeLen(&self): int {
    return if self.fault == Fault.Finished { self.sites.code_len } else { self.len }
}
