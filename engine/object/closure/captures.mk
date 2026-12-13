// Why: functions with more than MaxInlineCaptures, static DynEnv scopes, and module environments need a traced internal array of capture words.
// What: InstanceInternalCaptureList, CaptureListLayout, OffCaptureListCount, OffCaptureListWords, RegisterClosureTypes, CaptureListBytes, NewCaptureList, CaptureListLen, and LoadCaptureListAt.
// How: stores a raw 32-bit word count at byte 8 followed by traced value words that permit Object-tagged closure cell references in capture positions.

import elements
import oct_heap.trusted
import oct_heap.word
import oct_platform.vm

// The capture list: an engine-internal layout of `value` words in capture positions (V7), so a word naming a closure
// cell (CL1's Object-tagged form) is allowed in it. Three records use it: CL7's capture block (the captures of a
// function with more than `MaxInlineCaptures`, or the block siblings share, named by the function's one capture word),
// CL4's cell list of a `static` `DynEnv` entry, and CL6's binding cells of a module environment record. Word 0 is the
// header (`CaptureListLayout`, gc byte); word 1 the count n (raw, low 32 bits; it sizes the cell, O1); then n words.
// OCT: uses a dedicated internal layout instead of an Any store, because an Any store holds JavaScript-visible
// values where heap verification rejects Object-tagged closure cell references; this layout keeps those words in
// capture positions.

/// Engine-internal layout: the capture list. Registered by `RegisterClosureTypes`; the ids from 128
/// count up in `oct_object.cell` (139 is the strings' index), 250 to 255 are the element stores'.
export const InstanceInternalCaptureList: u16 = 140

/// The layout id of a capture list: an internal cell's shape id is its internal instance type.
export const CaptureListLayout: u32 = u32(InstanceInternalCaptureList)

/// Byte offset of a capture list's count.
export const OffCaptureListCount: u64 = 8

/// Byte offset of a capture list's first word.
export const OffCaptureListWords: u64 = 16

/// The capture list's row of the instance-type table: no word 1, one raw fixed word (the count), then the
/// counted `value` words in capture positions (QR6).
CaptureListDesc(): trusted.InstanceTypeDesc {
    return trusted.InstanceTypeDesc(
        instance_type: InstanceInternalCaptureList,
        fixed_internal_words: 1,
        flags: trusted.InstFlagInternalLayout | trusted.InstFlagNoWord1,
        var_count_offset: Trunc[u8](OffCaptureListCount),
        has_word1_refs: 0,
        var_unit: 8,
        var_kind: trusted.VarCaptures,
        field_kinds: [trusted.FieldKindRaw, 0, 0, 0, 0, 0, 0, 0],
    )
}

/// Registers the layouts this module owns in the cluster's instance-type table, after `cell.PopulateInstanceTypeTable`
/// for the capture list, called at cluster creation.
export RegisterClosureTypes(tbl: mut trusted.InstanceTypeTable): vm.Error!void {
    try tbl.Register(CaptureListDesc())
}

/// Byte size of a capture list of `n` words (O1).
export CaptureListBytes(n: u32): u64 {
    return OffCaptureListWords +% (u64(n) << 3)
}

/// Byte offset of word `j` of a capture list.
CaptureListOffset(j: u32): u64 {
    return OffCaptureListWords +% (u64(j) << 3)
}

/// Allocates a capture list holding `words` (CL4, CL6, CL7): captured values, or cells' capture words. One allocation
/// and n stores; never a sentinel.
export NewCaptureList(h: mut elements.ObjectHeap, words: []word.Value): vm.Error!u32 {
    n := Trunc[u32](Cast[u64](words.Len()))
    size := CaptureListBytes(n)
    idx := try h.Alloc(size, CaptureListLayout, 0)
    // The layout has no word 1 (`InstFlagNoWord1`): word 1 is the raw count word, written whole.
    if !h.StoreRaw64(idx, size, OffCaptureListCount, u64(n)) {
        fail vm.RangeError
    }
    var j: u32 = 0
    for w in words {
        if word.IsSentinel(w) || !h.InitValue(idx, size, CaptureListOffset(j), w) {
            fail vm.RangeError
        }
        j = j +% 1
    }
    return idx
}

/// Allocate a traced list before creating its entries. Undefined slots
/// are safe to walk during collection. Fill them with barriered stores.
export EmptyCaptureList(h: mut elements.ObjectHeap, n: u32): vm.Error!u32 {
    size := CaptureListBytes(n)
    idx := try h.Alloc(size, CaptureListLayout, 0)
    if !h.StoreRaw64(idx, size, OffCaptureListCount, u64(n)) {
        fail vm.RangeError
    }
    var j: u32 = 0
    for j < n {
        if !h.InitValue(idx, size, CaptureListOffset(j), word.Undefined) {
            fail vm.RangeError
        }
        j = j +% 1
    }
    return idx
}

/// Returns capture list `list`'s word count.
export CaptureListLen(h: &elements.ObjectHeap, list: u32): u32 {
    return h.LoadU32(list, OffCaptureListWords, OffCaptureListCount)
}

/// Returns word `j` of capture list `list` of `n` words: one load, bounded by the list's words (HV4), with `n` the
/// caller's (the code record's, or the scope descriptor's, count) rather than a load of the cell's own.
export LoadCaptureListAt(h: &elements.ObjectHeap, list: u32, n: u32, j: u32): word.Value {
    return h.LoadValue(list, CaptureListBytes(n), CaptureListOffset(j))
}
