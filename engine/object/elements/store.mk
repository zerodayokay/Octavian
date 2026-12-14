// Why: packed and holey lattice stores need low-level slot reads, writes, hole initialization, window adjustments, and capacity reallocation.
// What: store layout constants, HoleNaN, SlotWidth, LatticeStoreBytes, StoreView, ReadStore, ReadSlot, WriteSlot, WriteHole, NewLatticeStore, InstallStore, SetStoreLength, and Reallocate.
// How: stores length, capacity, and start in a 24-byte header followed by width-typed slots (plus a trailing presence bitmap for KindHoleyInt32) and canonicalizes NaNs to keep HoleNaN unambiguous.

import oct_base.bits
import oct_heap.cage
import oct_heap.trusted
import oct_heap.word
import oct_platform.vm
import tuning

// E3's header: word 0 (the store's layout id names its kind's layout, O4); word 1, length (32) | capacity (32);
// word 2, start (32) | 0; then `capacity` slots of the kind's width from byte 24, and for the holey Int32 store a
// presence bitmap of one bit per capacity slot after them. Capacity is the one field that sizes the cell (O1).

/// Byte offset of E3's length field.
export const OffStoreLength: u64 = 8

/// Byte offset of E3's capacity field, the one length field that sizes the cell (O1).
export const OffStoreCapacity: u64 = 12

/// Byte offset of E3's start field (E11).
export const OffStoreStart: u64 = 16

/// Byte offset of the first slot.
export const StoreHeaderBytes: u64 = 24

/// The hole of a Double store: a NaN no stored double ever has, since every stored NaN is canonical first (E8).
export const HoleNaN: u64 = 0xFFF8_0000_0000_0001

/// Returns the slot width in bytes of cell type `c` (E4).
export SlotWidth(c: u8): u64 {
    return if c == CellDouble || c == CellAny { 8 } else { 4 }
}

/// Returns the byte size of a lattice store of kind `k` with `cap` slots (E3, O1), a multiple of 8. u64 arithmetic on
/// zero-extended operands, so a corrupted capacity gives a wrong size, never a panic (CS20).
export LatticeStoreBytes(k: u8, cap: u32): u64 {
    var n := StoreHeaderBytes +% SlotWidth(CellOf(k)) *% u64(cap)
    if k == KindHoleyInt32 {
        n = n +% 4 *% ((u64(cap) +% 31) >> 5)
    }
    return (n +% 7) & ~u64(7)
}

/// A lattice store as one operation reads it, its header loaded once (E3). `idx` 0 is the empty store an object
/// without elements has, of length and capacity 0.
export struct StoreView {
    /// The store's cage index, 0 for none.
    export idx: u32
    /// The object's kind byte (O4: authoritative).
    export kind: u8
    /// Slots in use from `start` (E3).
    export len: u32
    /// Slots in the cell (E3).
    export cap: u32
    /// Slots skipped at the front (E11).
    export start: u32
    /// The cell's byte size, from its capacity (O1).
    export size: u64
}

/// Reads object `obj`'s kind byte, elements index and, when it has a store, the store's header (E3, O4); for a
/// Dictionary store, its entry capacity and size (its counts are the table's, TableLive).
export ReadStore(h: &ObjectHeap, obj: u32): StoreView {
    // One HV4 check for the object's two fields and one for the store's three (QR3's validated reader).
    oh := h.ReadCell(obj, cage.ObjectHeaderBytes)
    kind := oh.U8(cage.OffAux8) & cage.KindMask
    idx := oh.U32(cage.OffElements)
    if idx == 0 {
        return StoreView(idx: 0, kind: kind, len: 0, cap: 0, start: 0, size: 0)
    }
    if kind == KindDictionary {
        t := ViewTable(h, idx)
        return DictStoreView(&t)
    }
    sh := h.ReadCell(idx, StoreHeaderBytes)
    return LatticeView(&sh, idx, kind)
}

/// Read a lattice store's length, capacity and window from a checked
/// header. The same reader can then be resized for ReadStoreSlot.
export LatticeView(sh: &trusted.CellReader, idx: u32, kind: u8): StoreView {
    cap := sh.U32(OffStoreCapacity)
    return StoreView(
        idx: idx,
        kind: kind,
        len: sh.U32(OffStoreLength),
        cap: cap,
        start: sh.U32(OffStoreStart),
        size: LatticeStoreBytes(kind, cap),
    )
}

/// Returns the slot of element `i`: `(start + i) mod 2^32`, a wrapping add, so a corrupted start still names a slot
/// below 2^32 and the cell access bound holds with no second compare.
SlotOf(sv: &StoreView, i: u32): u32 {
    return sv.start +% i
}

/// Byte offset of slot `s` of a store of cell type `c`.
SlotOffset(c: u8, s: u32): u64 {
    return StoreHeaderBytes +% SlotWidth(c) *% u64(s)
}

/// Byte offset of the bitmap word holding slot `s`'s presence bit in a holey Int32 store of `cap` slots (E8).
BitmapWordOffset(cap: u32, s: u32): u64 {
    return StoreHeaderBytes +% 4 *% u64(cap) +% 4 *% u64(s >> 5)
}

/// Reads slot `s` of the store; none for a hole (E8). Int32 reads box to Int32, Ref32 to Object, and Double and Any
/// words are returned as stored (every Double store word is safe, E8).
export ReadSlot(h: &ObjectHeap, sv: &StoreView, s: u32): ?word.Value {
    return ReadStoreSlot(&h.ReadCell(sv.idx, sv.size), sv, s)
}

/// Reads a numeric or tagged slot through an already checked store cell.
/// The reader and header must describe the same live cell. Both expire
/// before any allocation, safepoint or mutation of the source array.
export ReadStoreSlot(reader: &trusted.CellReader, sv: &StoreView, s: u32): ?word.Value {
    if s >= sv.cap {
        return none
    }
    c := CellOf(sv.kind)
    off := SlotOffset(c, s)
    if c == CellAny {
        w := reader.Value(off)
        return if w == word.Hole { none } else { some(w) }
    }
    if c == CellDouble {
        w := reader.Value(off)
        return if w == HoleNaN { none } else { some(w) }
    }
    raw := reader.U32(off)
    if c == CellRef32 {
        return if raw == 0 { none } else { some(word.EncodeObjectUnchecked(raw)) }
    }
    if sv.kind == KindHoleyInt32 {
        bm := reader.U32(BitmapWordOffset(sv.cap, s))
        if (bm & (u32(1) << (s & 31))) == 0 {
            return none
        }
    }
    return some(bits.TagWord(word.TagInt32, raw))
}

/// Copies `n` packed elements from lattice store cell `store_idx` of `kind` into `out[0..n]` in one cell check.
/// Returns false for no store, non-packed kind, out-of-bounds length/capacity, or a hole.
export CopyPackedLatticeElements(h: &ObjectHeap, kind: u8, store_idx: u32, n: u32, out: mut []word.Value): bool {
    if n == 0 {
        return true
    }
    packed := kind == KindPackedInt32 || kind == KindPackedDouble || kind == KindPackedRef32 || kind == KindPackedAny
    if store_idx == 0 || !packed || Cast[int](n) > out.Len() {
        return false
    }
    sh := h.bt.ReadCell(h.c, store_idx, StoreHeaderBytes) else {
        return false
    }
    sv := LatticeView(&sh, store_idx, kind)
    if n > sv.len || sv.start > sv.cap || n > sv.cap -% sv.start {
        return false
    }
    r := sh.Resize(sv.size) else {
        return false
    }
    if kind == KindPackedRef32 {
        var off := StoreHeaderBytes +% 4 *% u64(sv.start)
        for i in 0..Cast[int](n) {
            raw := r.U32(off)
            if raw == 0 {
                return false
            }
            out[i] = word.EncodeObjectUnchecked(raw)
            off +%= 4
        }
        return true
    }
    if kind == KindPackedAny {
        var off := StoreHeaderBytes +% 8 *% u64(sv.start)
        for i in 0..Cast[int](n) {
            w := r.Value(off)
            if w == word.Hole {
                return false
            }
            out[i] = w
            off +%= 8
        }
        return true
    }
    if kind == KindPackedInt32 {
        var off := StoreHeaderBytes +% 4 *% u64(sv.start)
        for i in 0..Cast[int](n) {
            out[i] = bits.TagWord(word.TagInt32, r.U32(off))
            off +%= 4
        }
        return true
    }
    var off := StoreHeaderBytes +% 8 *% u64(sv.start)
    for i in 0..Cast[int](n) {
        w := r.Value(off)
        if w == HoleNaN {
            return false
        }
        out[i] = w
        off +%= 8
    }
    return true
}

/// Copies elements `0..n` of object `obj`'s packed lattice store into `out[0..n]` after one HV4 check of the store
/// cell (a native's bulk read of a packed array, where `GetElement` per element repeats the store header
/// read and the cell check). False, with `out` unspecified, for no store, a holey, Dictionary or non-lattice store,
/// fewer than `n` elements, `out` shorter than `n`, or a hole. Allocates nothing; the words are valid until the next
/// safepoint, as every element read's.
export CopyPackedElements(h: &ObjectHeap, obj: u32, n: u32, out: mut []word.Value): bool {
    if n == 0 {
        return true
    }
    oh := h.bt.ReadCell(h.c, obj, cage.ObjectHeaderBytes) else {
        return false
    }
    kind := oh.U8(cage.OffAux8) & cage.KindMask
    idx := oh.U32(cage.OffElements)
    return CopyPackedLatticeElements(h, kind, idx, n, out)
}

/// Returns `v` as a Double store holds it: an Int32 converted exactly, any NaN replaced by FFF8_0000_0000_0000 so the
/// hole NaN is never a stored double (E5, E8).
DoubleBits(v: word.Value): u64 {
    if word.IsInt32(v) {
        return word.Box(f64(word.UnboxInt32(v)))
    }
    d := word.UnboxDouble(v)
    return if d != d { word.CanonicalNaN } else { v }
}

/// Writes `v`, which fits the store's cell type, into slot `s`; a holey Int32 slot also sets its presence bit (E8). A
/// Ref32 or Any slot of a live store is written through the barrier; `fresh` says the store was allocated since the
/// last safepoint and the slot not yet written, so BR4's initializing store (no SATB read of the old word) serves.
/// Int32 and Double slots are raw words (BR4).
export WriteSlot(h: mut ObjectHeap, sv: &StoreView, s: u32, v: word.Value, fresh: bool): bool {
    c := CellOf(sv.kind)
    off := SlotOffset(c, s)
    if c == CellAny {
        return if fresh { h.InitValue(sv.idx, sv.size, off, v) } else { h.StoreValue(sv.idx, sv.size, off, v) }
    }
    if c == CellDouble {
        return h.StoreRaw64(sv.idx, sv.size, off, DoubleBits(v))
    }
    if c == CellRef32 {
        r := word.RefIndex(v)
        return if fresh { h.InitRef32(sv.idx, sv.size, off, r) } else { h.StoreRef32(sv.idx, sv.size, off, r) }
    }
    if !h.StoreRaw32(sv.idx, sv.size, off, Trunc[u32](v)) {
        return false
    }
    return sv.kind != KindHoleyInt32 || SetPresence(&*h, sv, s, true)
}

/// Writes the kind's hole into slot `s` (E8), through the barrier for the overwritten reference of a Ref32 or Any slot
/// (E11).
export WriteHole(h: mut ObjectHeap, sv: &StoreView, s: u32): bool {
    c := CellOf(sv.kind)
    off := SlotOffset(c, s)
    if c == CellAny {
        return h.StoreValue(sv.idx, sv.size, off, word.Hole)
    }
    if c == CellDouble {
        return h.StoreRaw64(sv.idx, sv.size, off, HoleNaN)
    }
    if c == CellRef32 {
        return h.StoreRef32(sv.idx, sv.size, off, 0)
    }
    if !h.StoreRaw32(sv.idx, sv.size, off, 0) {
        return false
    }
    return sv.kind != KindHoleyInt32 || SetPresence(&*h, sv, s, false)
}

/// Sets or clears slot `s`'s presence bit in a holey Int32 store; only the owning agent writes the bitmap, and no
/// collector reads it (raw words, BR4).
SetPresence(h: &ObjectHeap, sv: &StoreView, s: u32, present: bool): bool {
    off := BitmapWordOffset(sv.cap, s)
    bit := u32(1) << (s & 31)
    old := h.LoadU32(sv.idx, sv.size, off)
    return h.StoreRaw32(sv.idx, sv.size, off, if present { old | bit } else { old & ~bit })
}

/// Initializes slot `s` of a store allocated since the last safepoint with the kind's hole (AL7, BR4); a holey Int32
/// slot's presence bit is already clear (NewLatticeStore).
InitHole(h: mut ObjectHeap, sv: &StoreView, s: u32): bool {
    c := CellOf(sv.kind)
    off := SlotOffset(c, s)
    if c == CellAny {
        return h.InitValue(sv.idx, sv.size, off, word.Hole)
    }
    if c == CellDouble {
        return h.StoreRaw64(sv.idx, sv.size, off, HoleNaN)
    }
    return h.StoreRaw32(sv.idx, sv.size, off, 0)
}

/// Initializes slots `[from, to)` of a fresh store with holes.
InitHoles(h: mut ObjectHeap, sv: &StoreView, from: u32, to: u32): bool {
    if from >= to { return true }
    c := CellOf(sv.kind)
    off := SlotOffset(c, from)
    if c == CellDouble || c == CellAny {
        hole := if c == CellDouble { HoleNaN } else { word.Hole }
        return h.bt.FillRawSlots(h.c, sv.idx, sv.size, off, to - from, hole)
    }
    return h.bt.FillRaw32Slots(h.c, sv.idx, sv.size, off, to - from, 0)
}

/// Allocates a lattice store of kind `k` with `cap` slots, length `len` and start `start`, with a hole in every slot
/// outside the window `[start, start + len)` and every presence bit clear (E3). The caller writes every slot of the
/// window, with `WriteSlot(.., fresh: true)` or a hole, before the next safepoint (AL7), so no slot is written twice.
export NewLatticeStore(h: mut ObjectHeap, k: u8, cap: u32, len: u32, start: u32): vm.Error!StoreView {
    end := u64(start) +% u64(len)
    if cap > tuning.ElementsMaxStoreCapacity || end > u64(cap) {
        fail vm.RangeError
    }
    size := LatticeStoreBytes(k, cap)
    idx := try h.Alloc(size, LayoutOfKind(k), 0)
    sv := StoreView(idx: idx, kind: k, len: len, cap: cap, start: start, size: size)
    if !h.StoreRaw32(idx, size, OffStoreLength, len) || !h.StoreRaw32(idx, size, OffStoreCapacity, cap) {
        fail vm.RangeError
    }
    if !h.StoreRaw32(idx, size, OffStoreStart, start) || !h.StoreRaw32(idx, size, OffStoreStart +% 4, 0) {
        fail vm.RangeError
    }
    if k == KindHoleyInt32 {
        words := (cap +% (PresenceBits - 1)) / PresenceBits
        if words > 0 && !h.bt.FillRaw32Slots(h.c, idx, size, BitmapWordOffset(cap, 0), words, 0) {
            fail vm.RangeError
        }
    }
    if !InitHoles(h, &sv, 0, start) || !InitHoles(h, &sv, Trunc[u32](end), cap) {
        fail vm.RangeError
    }
    return sv
}

/// Points object `obj` at store `sv` and sets its kind byte, in that order (E1: one reference swapped; O4: the kind
/// byte follows the store, as E6's collector writes them). The store's index is a barriered `ref32` store (BR4).
export InstallStore(h: mut ObjectHeap, obj: u32, sv: &StoreView): bool {
    if !h.StoreRef32(obj, cage.ObjectHeaderBytes, cage.OffElements, sv.idx) {
        return false
    }
    return h.SetKind(obj, sv.kind)
}

/// Writes the store's length field (E3: a 4-byte relaxed store the marker never reads).
export SetStoreLength(h: &ObjectHeap, sv: mut StoreView, len: u32): bool {
    sv.len = len
    return h.StoreRaw32(sv.idx, sv.size, OffStoreLength, len)
}

/// Writes the store's start and length fields (E11).
SetStoreWindow(h: &ObjectHeap, sv: mut StoreView, start: u32, len: u32): bool {
    sv.start = start
    sv.len = len
    return h.StoreRaw32(sv.idx, sv.size, OffStoreStart, start) && h.StoreRaw32(sv.idx, sv.size, OffStoreLength, len)
}

/// Copies elements `[0, n)` of `src` into elements `[at, at + n)` of `dst`, a fresh store of a kind at least as wide,
/// by value, writing each destination slot once: E5's conversions are ReadSlot's boxing followed by WriteSlot's
/// encoding (Int32 to Double exactly; Double, Int32 and Ref32 into Any boxed), and a hole becomes the destination's.
CopyElementsAt(h: mut ObjectHeap, src: &StoreView, dst: &StoreView, n: u32, at: u32): vm.Error!void {
    if (src.kind == dst.kind && src.kind != KindHoleyInt32 && CopyPayload(h, src, dst, 0, at, n)) ||
        ExpandSlots(h, src, dst, n, at) {
        return
    }
    var i: u32 = 0
    for i < n {
        d := SlotOf(dst, at +% i)
        var written := false
        if v := ReadSlot(&*h, src, SlotOf(src, i)) {
            written = WriteSlot(h, dst, d, v, true)
        } else {
            written = InitHole(h, dst, d)
        }
        if !written {
            fail vm.RangeError
        }
        i = i +% 1
    }
}

/// Replaces `obj`'s store by a fresh one of kind `k` and capacity `cap`, start 0, holding its first `keep <= sv.len`
/// elements (none when it has no store); returns it (E1, E5; E11: a reallocation compacts `start` to 0). Allocates, so
/// a safepoint (E7).
export Reallocate(h: mut ObjectHeap, obj: u32, sv: &StoreView, k: u8, cap: u32, keep: u32): vm.Error!StoreView {
    dst := try NewLatticeStore(h, k, cap, keep, 0)
    try CopyElementsAt(h, sv, &dst, keep, 0)
    if !InstallStore(h, obj, &dst) {
        fail vm.RangeError
    }
    return dst
}
