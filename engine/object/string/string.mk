// Why: JavaScript strings use four internal cell representations (flat, rope, slice, thin) with uniform field accessors, constructors' heap state, and layout registration.
// What: FormFlat..FormThin, FlagAscii..FlagCanonicalNumeric, field offsets, FixedCellBytes, StrError, FlatCellSize, RegisterTypes, Cells, StrHeap, Resolved, and Layer.
// How: packs UTF-16 length, hash/index, byte length/right, and ref/breadcrumb/slice-offset into 32-byte headers and registers variable-size flat and index layouts with InstanceTypeTable.

import cell
import oct_base.hash
import oct_heap.barrier
import oct_heap.cage
import oct_heap.cx
import oct_heap.halo
import oct_heap.trusted
import oct_platform.vm

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + cell.Layer()
}

// The four string cell forms (flat, rope, slice, thin). An internal cell's shape id is its internal instance type,
// matching `oct_heap.walk`.

/// Shape id of a flat inline string: the bytes follow word 2.
export const FormFlat: u32 = u32(cell.InstanceInternalStringFlat)

/// Shape id of a rope: a concatenation node (left in word 2, right in word 3).
export const FormRope: u32 = u32(cell.InstanceInternalStringRope)

/// Shape id of a slice: a parent flat string and the byte and UTF-16 offsets into it.
export const FormSlice: u32 = u32(cell.InstanceInternalStringSlice)

/// Shape id of a thin string: a flattened rope or an interned original, forwarding to a flat target (T6, T14).
export const FormThin: u32 = u32(cell.InstanceInternalStringThin)

// Flags in word 0's `aux8`.

/// Every byte is below 0x80, so unit i is byte i (T1).
export const FlagAscii: u8 = 1 << 0
/// No lone surrogate: the bytes are valid UTF-8 (T4).
export const FlagUtf8: u8 = 1 << 1
/// Word 1's high half holds the hash (HS1), or the index value when `FlagArrayIndex` is set.
export const FlagHash: u8 = 1 << 2
/// The string is an atom (T14).
export const FlagAtom: u8 = 1 << 3
/// The string is the canonical decimal form of an integer in [0, 2^32 - 2]; word 1's high half holds that integer.
export const FlagArrayIndex: u8 = 1 << 4
/// Word 2's high half names the breadcrumb index (T13).
export const FlagHasIndex: u8 = 1 << 5
/// CanonicalNumericIndexString (ECMA-262 7.1.16) has been evaluated for this string (bit 6).
export const FlagCanonicalNumericComputed: u8 = 1 << 6
/// The string is a canonical numeric index string (bit 7; valid when `FlagCanonicalNumericComputed` is set).
export const FlagCanonicalNumeric: u8 = 1 << 7

// Field offsets. Words 1 and 2 split into two 32-bit halves, read and written at 4-byte width.

/// Word 1 low: the UTF-16 length.
export const OffUnits: u64 = 8
/// Word 1 high: the hash, or the array index's value.
export const OffHash: u64 = 12
/// Word 2 low: the byte length.
export const OffByteLen: u64 = 16
/// Word 2 high: breadcrumb index (flat), left (rope), parent (slice) or target (thin), a `ref32`.
export const OffRef: u64 = 20
/// Word 3 low: right (rope), byte offset (slice) or the cell's size (thin).
export const OffWord3: u64 = 24
/// Word 3 high: the slice's UTF-16 offset.
export const OffWord3Hi: u64 = 28
/// A flat string's first byte.
export const OffData: u64 = 24

/// Size of a rope, slice or thin cell, and the least size of a flat one.
export const FixedCellBytes: u64 = 32

/// A string past T10's limit: the caller throws a RangeError, before anything was allocated.
export error StringTooLong

/// Bytes that are not canonical WTF-8 (T9), refused at the host boundary.
export error InvalidWtf8

/// The errors a string constructor returns.
export type StrError = OutOfMemory | StringTooLong | InvalidWtf8

/// The size of a flat inline cell holding `byte_len` bytes: 24 bytes and the bytes padded to 8, at least 32.
export FlatCellSize(byte_len: u64): u64 {
    size := OffData +% ((byte_len +% 7) & ~u64(7))
    if size < FixedCellBytes {
        return FixedCellBytes
    }
    return size
}

/// Registers the rows of the variable string layouts in `tbl`, which this module owns:
/// a flat string, sized by its byte length at 16 and at least one word of bytes (32 bytes in all); a thin
/// string, sized by the cell size it kept, at 24 (OS6); and the breadcrumb index, sized by its entry-word count at 8.
/// The rope and slice rows are fixed-size and `oct_object.cell`'s.
export RegisterTypes(tbl: mut trusted.InstanceTypeTable): vm.Error!void {
    raw := trusted.FieldKindRaw
    ref_hi := trusted.FieldKindRef32Hi
    try tbl.Register(cell.InternalVarLayout(cell.InstanceInternalStringFlat, 2, [raw, ref_hi, 0, 0, 0, 0, 0, 0], trusted.InstFlagVarMinWord, OffByteLen, 1, trusted.VarRaw))
    try tbl.Register(cell.InternalVarLayout(cell.InstanceInternalStringThin, 3, [raw, ref_hi, raw, 0, 0, 0, 0, 0], 0, OffWord3, 1, trusted.VarSizeBytes))
    try tbl.Register(cell.InternalVarLayout(InstanceInternalStringIndex, 1, [raw, 0, 0, 0, 0, 0, 0, 0], 0, OffCrumbWords, 8, trusted.VarRaw))
}

/// What a read of string cells needs: the cage and the block table whose checked accessors reach every live block.
export plain view struct Cells {
    /// The object cage the cells live in.
    export c: &cage.Cage
    /// The block descriptors behind the checked cell accessors (HV4).
    export bt: &trusted.BlockTable
}

/// Heap state needed by string constructors: the
/// nursery for private strings, the large-object space past `halo.MediumMaxBytes`, the cluster-owned public
/// blocks for atoms, the barrier for forwarding stores, the object-state record's cursor cache, and the
/// cluster secret; `octavian` builds one from the agent's parts.
export view struct StrHeap {
    export c: &cage.Cage
    export tbl: &vm.ReservationTable
    export pool: &trusted.TrustedPool
    export bt: mut trusted.BlockTable
    export chunks: mut halo.ChunkPool
    export agent_cx: mut cx.Cx
    /// The agent's nursery, whose request path a full open block takes.
    export nursery: mut halo.Nursery
    export old: mut halo.OldAllocator
    export large: mut halo.LargeAllocator
    export public: mut halo.PublicBlockAllocator
    export bctx: mut barrier.BarrierContext
    export state: &halo.AgentObjectState
    export secret: hash.Secret
}

/// The read view of this heap.
export StrHeap.Cells(&self): Cells from self {
    return Cells(c: self.c, bt: &*self.bt)
}

/// Allocates a private string cell and initializes word 0. Large cells take AL6's path. A failed small or medium
/// bump requests collection only when attached (AL3). Once the attached nursery reaches its cap, AL4 places the cell.
StrHeap.AllocPrivate(mut self, size: u64, form: u32, flags: u8, depth: u16): OutOfMemory!(idx: u32, old: bool) {
    if halo.Flagged(&*self.agent_cx) {
        fail OutOfMemory
    }
    if size > halo.MediumMaxBytes {
        idx := self.large.AllocLarge(self.c, self.tbl, self.pool, mut *self.bt, mut *self.chunks, &*self.agent_cx, size, form, flags, false, none) else {
            if self.chunks.OomTriggered() {
                self.agent_cx.flags = self.agent_cx.flags | cx.FlagIntegrity
            }
            fail OutOfMemory
        }
        return (idx: idx, old: true)
    }
    // A cell the bump places lies in the open block, whose bounds the cursor gives.
    var in_open := true
    idx := halo.BumpAlloc(mut *self.agent_cx, size) else {
        in_open = false
        got := self.nursery.Request(self.c, self.tbl, self.pool, mut *self.bt, mut *self.chunks, mut *self.agent_cx, size, self.nursery.Attached()) else {
            if self.chunks.OomTriggered() {
                self.agent_cx.flags = self.agent_cx.flags | cx.FlagIntegrity
            }
            fail OutOfMemory
        }
        young := got else {
            return try self.Spill(size, form, flags, depth)
        }
        young
    }
    placed := if in_open {
        self.nursery.InitPlacementOpen(self.c, &*self.agent_cx, idx, size, form, flags, 0, depth)
    } else {
        self.nursery.InitPlacement(self.c, &*self.bt, idx, size, form, flags, 0, depth)
    }
    if !placed {
        self.agent_cx.flags = self.agent_cx.flags | cx.FlagIntegrity
        fail OutOfMemory
    }
    return (idx: idx, old: false)
}

/// Places a spill in the agent's old allocator with AL4's barrier bit and allocation-black marks.
StrHeap.Spill(mut self, size: u64, form: u32, flags: u8, depth: u16): OutOfMemory!(idx: u32, old: bool) {
    idx := self.old.AllocOld(self.c, self.tbl, self.pool, mut *self.bt, mut *self.chunks, &*self.agent_cx, size, form, flags, none) else {
        if self.chunks.OomTriggered() {
            self.agent_cx.flags = self.agent_cx.flags | cx.FlagIntegrity
        }
        fail OutOfMemory
    }
    if depth != 0 && !self.bt.CellCasAux16(self.c, idx, size, 0, depth).ok {
        // The allocator already advanced. Leave a walkable span if the private header could not be completed.
        if !halo.WriteFillerCell(self.c, mut *self.bt, idx, size, false) {
            self.agent_cx.flags = self.agent_cx.flags | cx.FlagIntegrity
        }
        fail OutOfMemory
    }
    return (idx: idx, old: true)
}

/// Allocates a private string cell directly in old space (or large space past `halo.MediumMaxBytes`),
/// never in the nursery. Used by snapshot restore so restored old-space cells cannot hold unremembered
/// references into nursery blocks.
StrHeap.AllocPretenured(mut self, size: u64, form: u32, flags: u8): OutOfMemory!u32 {
    if halo.Flagged(&*self.agent_cx) {
        fail OutOfMemory
    }
    if size > halo.MediumMaxBytes {
        idx := self.large.AllocLarge(self.c, self.tbl, self.pool, mut *self.bt, mut *self.chunks, &*self.agent_cx, size, form, flags, false, none) else {
            if self.chunks.OomTriggered() {
                self.agent_cx.flags = self.agent_cx.flags | cx.FlagIntegrity
            }
            fail OutOfMemory
        }
        return idx
    }
    idx := self.old.AllocPretenured(self.c, self.tbl, self.pool, mut *self.bt, mut *self.chunks, &*self.agent_cx, size, form, flags, none) else {
        if self.chunks.OomTriggered() {
            self.agent_cx.flags = self.agent_cx.flags | cx.FlagIntegrity
        }
        fail OutOfMemory
    }
    return idx
}

/// The BR4 initializing store for a fresh string's reference field. Nursery cells take a plain store.
StrHeap.InitRef(mut self, placed: (idx: u32, old: bool), off: u64, val: u32) {
    if placed.old {
        _ = barrier.InitOldRef32Barrier(self.c, mut *self.bt, mut *self.bctx, mut *self.agent_cx, placed.idx, FixedCellBytes, off, val)
    } else {
        _ = self.bt.CellStoreRef32(self.c, placed.idx, FixedCellBytes, off, val)
    }
}

/// Allocates a public pinned cell in the cluster-owned public blocks, for atoms and shared breadcrumbs;
/// one past `halo.MediumMaxBytes` goes to the public large chunks (AL6).
export StrHeap.AllocPublicPinned(mut self, size: u64, form: u32, flags: u8): OutOfMemory!u32 {
    idx := self.public.AllocPublic(self.c, self.tbl, self.pool, mut *self.bt, mut *self.chunks, &*self.agent_cx, size, form, flags, true, none) else {
        fail OutOfMemory
    }
    return idx
}

/// Stores a `ref32` field of a string cell through BR1's `ref32` barrier (T6).
StrHeap.StoreRef(mut self, idx: u32, off: u64, val: u32): bool {
    return barrier.WriteBarrierRef32(self.c, mut *self.bt, mut *self.bctx, mut *self.agent_cx, idx, FixedCellBytes, off, val)
}

// Header reads. Every form is at least `FixedCellBytes`, so words 0 to 3 are read with that size (HV4 then checks
// the offset against it); a flat string's bytes are read with its full size (`bytes.mk`).

/// The cell's shape id: its form, or something else when `idx` is not a string.
export Cells.Form(&self, idx: u32): u32 {
    return self.bt.CellLoadShapeId(self.c, idx, FixedCellBytes)
}

/// Word 0's flags, at their own width.
export Cells.Flags(&self, idx: u32): u8 {
    return self.bt.CellLoadAux8(self.c, idx, FixedCellBytes)
}

/// The gc byte (O3).
export Cells.Gc(&self, idx: u32): u8 {
    return self.bt.CellLoadGc(self.c, idx, FixedCellBytes)
}

/// A rope's depth, `aux16`, at its own width.
export Cells.Depth(&self, idx: u32): u16 {
    return self.bt.CellLoadAux16(self.c, idx, FixedCellBytes)
}

/// The UTF-16 length.
export Cells.Units(&self, idx: u32): u32 {
    return self.bt.CellLoadRef32(self.c, idx, FixedCellBytes, OffUnits)
}

/// The byte length.
export Cells.ByteLen(&self, idx: u32): u32 {
    return self.bt.CellLoadRef32(self.c, idx, FixedCellBytes, OffByteLen)
}

/// Word 1's high half: the hash, or the array index's value.
export Cells.HashField(&self, idx: u32): u32 {
    return self.bt.CellLoadRef32(self.c, idx, FixedCellBytes, OffHash)
}

/// Word 2's high half: breadcrumbs, left, parent or target.
export Cells.Ref(&self, idx: u32): u32 {
    return self.bt.CellLoadRef32(self.c, idx, FixedCellBytes, OffRef)
}

/// Word 3's low half: right, the slice's byte offset or the thin cell's size.
export Cells.Word3(&self, idx: u32): u32 {
    return self.bt.CellLoadRef32(self.c, idx, FixedCellBytes, OffWord3)
}

/// Word 3's high half: the slice's UTF-16 offset.
export Cells.Word3Hi(&self, idx: u32): u32 {
    return self.bt.CellLoadRef32(self.c, idx, FixedCellBytes, OffWord3Hi)
}

/// True for a cell of one of the four string forms.
export IsStringForm(form: u32): bool {
    return form >= FormFlat && form <= FormThin
}

/// A string cell reached through any thin forwarding, with its form, so a caller reads the form once.
export struct Resolved {
    export idx: u32
    export form: u32
}

/// Follows a thin string to the cell that holds its contents (T6, T14). A thin string forwards to a flat one, which
/// interning may itself turn thin, forwarding to its atom (a flattened rope whose flat result is then interned), so
/// at most two steps; the scavenge short-cuts both (NU3).
export Cells.Resolve(&self, idx: u32): Resolved {
    var cur := idx
    var form := self.Form(cur)
    for _ in 0..2 {
        if form != FormThin {
            return Resolved(idx: cur, form: form)
        }
        cur = self.Ref(cur)
        form = self.Form(cur)
    }
    return Resolved(idx: cur, form: form)
}

/// The cell `Resolve` reaches.
export Cells.Unthin(&self, idx: u32): u32 {
    return self.Resolve(idx).idx
}

/// The size of string cell `idx`: its flat size, or the fixed size of the other forms (a thin string records the size
/// it kept, OS6).
export Cells.CellSize(&self, idx: u32): u64 {
    form := self.Form(idx)
    if form == FormFlat {
        return FlatCellSize(u64(self.ByteLen(idx)))
    }
    if form == FormThin {
        return u64(self.Word3(idx))
    }
    return FixedCellBytes
}

/// Sets flag bits on a private string (only while private) by one byte-wide fetch-or.
Cells.SetFlags(&self, idx: u32, bits: u8) {
    _ = self.bt.CellFetchOrAux8(self.c, idx, FixedCellBytes, bits)
}

/// Initializes the raw fields in words 1 and 2 of a fresh cell (AL1).
Cells.InitHeader(&self, idx: u32, units: u32, hash32: u32, byte_len: u32) {
    _ = self.bt.CellStoreRef32(self.c, idx, FixedCellBytes, OffUnits, units)
    _ = self.bt.CellStoreRef32(self.c, idx, FixedCellBytes, OffHash, hash32)
    _ = self.bt.CellStoreRef32(self.c, idx, FixedCellBytes, OffByteLen, byte_len)
}

/// Initializes the raw offsets of a fresh slice.
Cells.InitSliceOffsets(&self, idx: u32, lo: u32, hi: u32) {
    _ = self.bt.CellStoreRef32(self.c, idx, FixedCellBytes, OffWord3, lo)
    _ = self.bt.CellStoreRef32(self.c, idx, FixedCellBytes, OffWord3Hi, hi)
}
