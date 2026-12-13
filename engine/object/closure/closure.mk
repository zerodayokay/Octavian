// Why: JavaScript function objects carry a function table index, owning realm id, capture count, optional home object, and inline capture slots.
// What: FunctionFixedWords, MaxInlineCaptures, offset constants, FunctionInternalWords, FunctionCellSize, NewObjectCell, NewFunction, InitCapture, FunctionIndex, CaptureCount, FunctionRealmId, InitFunctionRealm, SetHomeObject, HomeObject, LoadCapture, LoadCaptureAny, FunctionState, and Layer.
// How: packs function index, capture count, realm id, and home object into three fixed internal words ahead of k inline capture words and inline property slots.

import cell
import elements
import oct_heap.cage
import oct_heap.trusted
import oct_heap.word
import oct_platform.vm

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + cell.Layer() + elements.Layer()
}

// The function layout (matching the rows `cell.PopulateInstanceTypeTable` registers for the seven
// function types): object word 1, then three fixed internal words, the function index (raw; the index of the
// function's code-table function entry, which also names its function state record), the capture count k (raw,
// its low 32 bits size the cell, O1) and the home object (a value), then k capture words (`value` fields in capture
// positions, V7), then the property slots. The shape's internal-words field counts the fixed words plus k (S9), so O7's
// slot offset is unchanged and a capture is at a constant offset per function.

/// The fixed internal words of every function layout (CL1).
export const FunctionFixedWords: u32 = 3

/// Byte offset of the function index (raw).
export const OffFunctionIndex: u64 = 16

/// Byte offset of the capture count k (raw; low 32 bits size the cell, O1; high 32 bits hold owning realm id).
export const OffCaptureCount: u64 = 24

/// Byte offset of the owning realm id (raw u32 in high 32 bits of OffCaptureCount, preserving OffFunctionFlags at +20).
export const OffFunctionRealm: u64 = 28

/// Byte offset of the home object (a value, `undefined` for none; `super`).
export const OffHomeObject: u64 = 32

/// Byte offset of capture word 0: `16 + 8 x FunctionFixedWords` (CL1).
export const OffFirstCapture: u64 = 40

/// The most captures a function holds inline (CL1, section 3.1; a target): one with more holds them in a capture
/// block named by its one capture word (CL7).
export const MaxInlineCaptures: u32 = 64

/// The class constructor appends one traced slot for its instance element
/// definitions, after all inline lexical captures or the CL7 overflow word.
/// Neither Lumen capture numbers nor native capture offsets change.
export const MaxClassCaptures: u32 = MaxInlineCaptures + 1

/// No initial slot values: `NewObjectCell` fills every inline slot with `undefined`.
export const NoSlots: [0]word.Value = []

/// Byte offset of capture word `j` from the function cell's start: a constant per function (CL1).
export CaptureOffset(j: u32): u64 {
    return OffFirstCapture +% (u64(j) << 3)
}

/// The internal-words field of a function's root shape with `k` inline captures (CL1, S9): the fixed words plus k.
export FunctionInternalWords(k: u32): u32 {
    return FunctionFixedWords +% k
}

/// Byte size of a function cell with `k` inline captures and `inline_cap` property slots (CL1, O1).
export FunctionCellSize(k: u32, inline_cap: u32): u64 {
    return cell.ObjectCellSize(FunctionInternalWords(k), inline_cap)
}

/// Allocates an object cell of shape `shape_id` (record `rec`) with kind byte `kind`, no elements and no overflow
/// store, its first inline slots `slots` (the shape's first properties in slot order, JavaScript values, V7) and every
/// other inline slot `undefined` (AL1, AL7): each field is written once. The caller writes the internal words before
/// the next safepoint, so it allocates any cell they name first. Returns the cell and its byte size (O1: from the
/// shape's internal words and inline capacity).
export NewObjectCell(
    h: mut elements.ObjectHeap,
    shape_id: u32,
    rec: &trusted.ShapeRecord,
    kind: u8,
    slots: []word.Value,
): vm.Error!(idx: u32, size: u64) {
    words := u32(rec.internal_words)
    if Cast[u64](slots.Len()) > u64(rec.inline_cap) || Cast[u64](slots.Len()) > u64(rec.prop_count) {
        fail vm.RangeError
    }
    size := cell.ObjectCellSize(words, u32(rec.inline_cap))
    idx := try h.Alloc(size, shape_id, kind)
    // Word 1's two `ref32` halves, both 0, in one checked write (0 needs no barrier).
    if !h.Blocks().CellInitWord1(h.Cage(), idx, size, 0, 0) {
        fail vm.RangeError
    }
    var off := cell.InlineSlotOffset(words, 0)
    for v in slots {
        if word.IsSentinel(v) || word.IsInternalSpecial(v) || !h.InitValue(idx, size, off, v) {
            fail vm.RangeError
        }
        off = off +% 8
    }
    end := cell.InlineSlotOffset(words, u32(rec.inline_cap))
    for off < end {
        if !h.InitValue(idx, size, off, word.Undefined) {
            fail vm.RangeError
        }
        off = off +% 8
    }
    return (idx: idx, size: size)
}

/// Makes a function object (CL1): a cell of root-or-later shape `shape_id`, whose record `rec` has a function instance
/// type and `3 + captures.Len()` internal words, naming function index `fn_index`, with home object `home` (an object,
/// or `undefined` for none) and the captures copied in (CL7: one allocation and k stores). A capture is a captured
/// value or a cell's capture word (`CellCapture`); a function with more than `MaxInlineCaptures` holds one capture word
/// naming its capture block.
/// OCT: constructs the heap object half of a function; runtime function-entry binding happens above this layer.
export NewFunction(
    h: mut elements.ObjectHeap,
    shape_id: u32,
    rec: &trusted.ShapeRecord,
    fn_index: u32,
    home: word.Value,
    captures: []word.Value,
): vm.Error!u32 {
    k := Trunc[u32](Cast[u64](captures.Len()))
    limit := if rec.instance_type == cell.InstanceClassConstructor { MaxClassCaptures } else { MaxInlineCaptures }
    if !cell.IsFunctionType(rec.instance_type) || k > limit || u32(rec.internal_words) != FunctionInternalWords(k) {
        fail vm.RangeError
    }
    if home != word.Undefined && !word.IsObject(home) {
        fail vm.RangeError
    }
    home_r := elements.PushWordRoot(h.root_scope, home)
    defer home_r.Pop()
    o := try NewObjectCell(h, shape_id, rec, elements.KindPackedAny, &NoSlots)
    if !h.StoreRaw64(o.idx, o.size, OffFunctionIndex, u64(fn_index)) || !h.StoreRaw64(o.idx, o.size, OffCaptureCount, u64(k)) {
        fail vm.RangeError
    }
    if !h.InitValue(o.idx, o.size, OffHomeObject, home_r.Get()) {
        fail vm.RangeError
    }
    var j: u32 = 0
    for v in captures {
        if word.IsSentinel(v) || !h.InitValue(o.idx, o.size, CaptureOffset(j), v) {
            fail vm.RangeError
        }
        j = j +% 1
    }
    return o.idx
}

/// Installs capture `j` of new function `f` (a cell of `size` bytes, NewFunction's) as `v`: the install step of a
/// function made with undefined captures, whose captures are read from their rooted places after the allocation
/// Initializing store: nothing may allocate between `NewFunction` and the last capture's install.
export InitCapture(h: mut elements.ObjectHeap, f: u32, size: u64, j: u32, v: word.Value): bool {
    if word.IsSentinel(v) || j >= MaxInlineCaptures {
        return false
    }
    return h.InitValue(f, size, CaptureOffset(j), v)
}

/// Returns function `f`'s function index: the index of its code-table function entry and of its function
/// state record, through which the layers above read its code record's name, `length`, kind and captures.
export FunctionIndex(h: &elements.ObjectHeap, f: u32): u32 {
    return h.LoadU32(f, OffCaptureCount, OffFunctionIndex)
}

/// Returns function `f`'s capture count k (CL1).
export CaptureCount(h: &elements.ObjectHeap, f: u32): u32 {
    return h.LoadU32(f, OffHomeObject, OffCaptureCount)
}

/// Returns function `f`'s owning realm id (0 when unset, stored in high 32 bits of OffCaptureCount).
export FunctionRealmId(h: &elements.ObjectHeap, f: u32): u32 {
    return h.LoadU32(f, OffHomeObject, OffFunctionRealm)
}

/// Writes function `f`'s capture count `k` and owning `realm_id` into `OffCaptureCount` (initializing store).
export InitFunctionRealm(h: mut elements.ObjectHeap, f: u32, size: u64, k: u32, realm_id: u32): bool {
    return h.StoreRaw64(f, size, OffCaptureCount, u64(k) | (u64(realm_id) << 32))
}

/// Writes function `f`'s `[[HomeObject]]` (a barriered store; `undefined` or an Object).
export SetHomeObject(h: mut elements.ObjectHeap, f: u32, size: u64, home: word.Value): bool {
    if home != word.Undefined && !word.IsObject(home) {
        return false
    }
    return h.StoreValue(f, size, OffHomeObject, home)
}

/// Returns function `f`'s home object (`undefined` for none).
export HomeObject(h: &elements.ObjectHeap, f: u32): word.Value {
    return h.LoadValue(f, OffFirstCapture, OffHomeObject)
}

/// Returns capture word `j` of function `f` with `k` captures (CL1): one load at a constant offset, bounded by the
/// function's capture words (HV4 checks the access against them), with `k` the caller's (the code record's capture
/// count, which the verifier holds every `LdCapture` below, LV14) rather than a load of the cell's own.
export LoadCapture(h: &elements.ObjectHeap, f: u32, k: u32, j: u32): word.Value {
    return h.LoadValue(f, CaptureOffset(k), CaptureOffset(j))
}

/// Returns capture word `j` of function `f`, transparently handling both inline captures (`k <= MaxInlineCaptures`)
/// and overflow capture blocks (CL7). An overflowing class also has its instance
/// definitions at slot 1. A constructor with no lexical captures never reads slot 0 here.
export LoadCaptureAny(c: &cage.Cage, bt: &trusted.BlockTable, f: u32, j: u32): word.Value {
    k := bt.CellLoadRef32(c, f, OffHomeObject, OffCaptureCount)
    if k == 0 {
        return word.Undefined
    }
    if k <= 2 {
        first := bt.CellLoadValue(c, f, CaptureOffset(k), OffFirstCapture)
        if word.IsObject(first) {
            list := word.RefIndex(first)
            if bt.CellLoadShapeId(c, list, cage.CellHeaderBytes) == CaptureListLayout {
                n := bt.CellLoadRef32(c, list, OffCaptureListWords, OffCaptureListCount)
                if j >= n {
                    return word.Undefined
                }
                return bt.CellLoadValue(c, list, CaptureListBytes(n), CaptureListBytes(j))
            }
        }
        if j == 0 {
            return first
        }
    }
    if j >= k {
        return word.Undefined
    }
    return bt.CellLoadValue(c, f, CaptureOffset(k), CaptureOffset(j))
}

/// Returns function `f`'s function state record: its code pointer and verified bit, read through the
/// function index; none for an index with no live record (SX8). The code record's own fields are `oct_front.lumen`'s.
export FunctionState(h: &elements.ObjectHeap, states: &trusted.FnStateTable, f: u32): ?trusted.FnState {
    return states.Get(FunctionIndex(h, f))
}
