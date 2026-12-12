// Why: every heap object carries a 32-bit shape id that must resolve lock-free to layout, property descriptors, and verification contexts in trusted space.
// What: ShapeRecord, InvalidShapeRecord, ShapeTable, ShapeRef, ShapeLookupView, RetiredFeedbackReclaimer, VerifyContext, AtomicPageRun, VerifyReadShape, VerifyCheckCell, VerifyContextShapes, and shape/slot constants.
// How: packs 48-byte ShapeRecords into 64-byte cache-line slots inside a masked TrustedTable partitioned into 1024-slot owner segments, retires freed shapes until epoch reclamation, and recycles emptied segments.

import cage
import cx
import oct_base.bits
import oct_platform.native
import oct_platform.vm
import std.atomic
import std.build
import std.mem
import std.raw

/// Default maximum reserved entries in a cluster's shape table (2^24 one-line slots = 1 GiB of address space).
export const DefaultShapeTableMaxEntries: u32 = 16_777_216

/// Default initial committed entries in a cluster's shape table (power of two).
export const DefaultShapeTableInitEntries: u32 = 1024

/// Ids handed out per owner segment: the cluster's and each agent's.
export const ShapeSegmentSize: u32 = 1024

/// Shape id 0 is always the invalid shape, whose instance type (0) matches no guard.
export const InvalidShapeId: u32 = 0

/// Ids 1 to 255 are the internal layouts', so the cluster's first segment hands out
/// ids from 256.
export const FirstDynamicShapeId: u32 = 256

/// Shape owners are the cluster (0) and agent slot indexes, which are 16-bit.
export const MaxShapeOwners: u32 = 65536

/// Immutable shape record: 48 bytes, copied in and out a word at a time; the two
/// words written after publication (the transitions and the own-key table, S14) live beside it in the shape's slot and
/// are read only atomically.
export struct ShapeRecord {
    /// Object instance type (0 only for the invalid shape).
    export instance_type: u16
    /// Shape flags (extensible, sealed, frozen, dictionary, ...; 3.1, S10).
    export flags: u16
    /// Inline property slot capacity (O8, at most 64).
    export inline_cap: u8
    /// Internal words, capture words included (O9, CL1, S9).
    export internal_words: u8
    /// n, the number of descriptors valid for this shape (S13).
    export prop_count: u16
    /// 0 for a cluster shape, else the owning agent's slot index (S12).
    export owner: u32
    /// The shape this one was reached from (0 for a root shape; S11).
    export parent: u32
    /// Tagged prototype word: intrinsic number, cage index of an object, or null (S3, S12).
    export prototype: u64
    /// The edge's key from the parent: a key's cage index, a prototype word or a capacity (S11).
    export transition_key: u64
    /// The edge's kind from the parent (S11).
    export transition_kind: u8
    /// The edge's attributes byte (S11, S13).
    export transition_attrs: u8
    /// Realm subspace: 0 for an agent's primary realm and for public shapes (S4).
    export realm_subspace: u16
    /// Index into the cluster's field-feedback table (S17).
    export field_feedback: u32
    /// The descriptor array; this shape reads its first `prop_count` entries (S13).
    export descriptors: DescArray
}

/// The invalid shape: every free slot, slot 0, and each freed id's slot after the epoch hold it.
export const InvalidShapeRecord: ShapeRecord = ShapeRecord(
    instance_type: 0,
    flags: 0,
    inline_cap: 0,
    internal_words: 0,
    prop_count: 0,
    owner: 0,
    parent: 0,
    prototype: 0,
    transition_key: 0,
    transition_kind: 0,
    transition_attrs: 0,
    realm_subspace: 0,
    field_feedback: 0,
    descriptors: NoDescArray,
)

/// Returns true unless this is the invalid shape (its instance type matches no guard).
export ShapeRecord.IsValid(&self): bool {
    return self.instance_type != 0
}

/// One shape's 64-byte slot, an entry of the id-indexed table: the immutable record, then the
/// transitions word and the own-key word, which other tasks access only atomically and in place (S14).
struct ShapeSlot {
    rec: ShapeRecord
    transitions: u64
    own_keys: u64
}

/// Bit 0 of the own-key word: the id is live (allocated and not freed). An own-key table is 8-aligned, so the bit
/// never names one, and PublishOwnKeys' compare-and-swap from the bit alone fails once it is clear.
const SlotLive: u64 = 1

/// A free slot: the invalid shape, not live, all zero bytes, so the table grows by committing pages and writing
/// nothing (TrustedTable.GrowZeroed).
const FreeShapeSlot: ShapeSlot = ShapeSlot(rec: InvalidShapeRecord, transitions: 0, own_keys: 0)

/// Bytes per slot: one cache line, so a record read touches one line.
export const ShapeSlotBytes: u64 = 64

const OffSlotTransitions: u64 = Trunc[u64](mem.OffsetOf[ShapeSlot]("transitions"))
const OffSlotOwnKeys: u64 = Trunc[u64](mem.OffsetOf[ShapeSlot]("own_keys"))

/// Sentinel owner written into recycled segments on the segment free list (outside `[0, MaxShapeOwners)`).
const SegmentFreeOwner: u32 = 0xFFFF_FFFF

const SegmentStateClosed: u32 = 0
const SegmentStateOpen: u32 = 1
const SegmentStateFree: u32 = 2

/// One owner's segment of `ShapeSegmentSize` ids; its first id is `index * ShapeSegmentSize`.
struct ShapeSegment {
    owner: u32
    next_id: u32
    limit_id: u32
    free_head: u32
    retired_head: u32
    next_open: u32
    open: u32
    active_count: u32
}

/// Allocator state, changed only under `ShapeTable.alloc`.
struct ShapeAllocState {
    next_seg: u32
    segs_committed: u64
    free_committed: u64
    owners_committed: u64
    free_seg_head: u32
    live_segs: u32
}

/// Callback invoked by `ShapeTable.ReleaseRetiredShapesWithStore` (outside `ShapeTable.alloc`) when the last shape
/// referencing a descriptor array retires and its paired field-feedback run can be reclaimed.
export interface RetiredFeedbackReclaimer {
    FreeFeedbackRun(mut self, base: u32, len: u32)
}

/// Resources snapshotted from a retired slot before clearing it, freed outside the `ShapeTable.alloc` leaf lock.
struct RetiredSlotResources {
    descriptors: DescArray
    field_feedback: u32
    transitions: u64
    own_keys: u64
}

/// Cluster-wide shape table: `slots` is the id-indexed `TrustedTable` of
/// one-line slots holding each record inline, so a read is one masked address and the record's fields. A free slot
/// holds the invalid shape; a freed id stays readable until the epoch and is then overwritten with it. Ids are handed
/// out in segments of `ShapeSegmentSize` per owner, each owner allocating from its open segments in O(1).
export linear view struct ShapeTable {
    slots: vm.TrustedTable[ShapeSlot]
    segs: vm.Reservation
    id_state: vm.Reservation
    owner_open: vm.Reservation
    max_segs: u32
    // A leaf, taken under a transition stripe: it takes no lock, only commits.
    // lock shape-id allocator lock
    alloc: atomic.Spin[ShapeAllocState]
}

/// Commits `res` from `cur` bytes up to at least `needed` bytes, a page at a time; returns the new committed size.
CommitPrefix(res: &vm.Reservation, cur: u64, needed: u64): vm.Error!u64 {
    if needed <= cur {
        return cur
    }
    target := bits.AlignUpU64(needed, vm.PageBytes) else {
        fail vm.RangeError
    }
    if target > res.Size() {
        fail OutOfMemory
    }
    try res.Commit(cur, target -% cur)
    return target
}

ReserveFor(bytes: u64): vm.Error!vm.Reservation {
    size := bits.AlignUpU64(bytes, vm.GranuleAlign) else {
        fail vm.RangeError
    }
    return try vm.Reservation.ReserveRegion(size)
}

/// Reads a `T` at `addr`, an aligned place this table committed that no other task writes while it is read: a
/// segment, a free link or an owner word, each changed only under `ShapeTable.alloc`. Records go through `LoadRecord`.
ReadAt[T: Plain](addr: u64): T {
    return RawRead[T](addr)
}

/// Words in a shape record: it is copied in and out a word at a time (trusted-tables Q2-T).
const RecordWords: int = SizeOf[ShapeRecord]() / 8

/// The `w`th word of the record in the slot at `slot`.
RecordWord(slot: u64, w: int): &atomic.Atomic[u64] {
    return SlotWord(slot +% (Cast[u64](w) << 3))
}

/// Reads the record in the slot at `slot` by relaxed word loads (trusted-tables Q2-T): a live id reaches its slot only
/// after the release that published it, and a slot is rewritten only while its id is not live, so a legitimate reader
/// sees one whole record; a corrupted id masked onto a slot being rewritten reads a mix of two records, each field of
/// which is bounded where it is used, and no data race (Mk R19, `doc/memory.md:1913`@0373fed2). Plain loads on x86-64.
LoadRecord(slot: u64): ShapeRecord {
    return RawReadPlainWords[ShapeRecord, 10](slot, 0, RecordWords)
}

/// Writes `rec` into the slot at `slot` by relaxed word stores, the copy `LoadRecord` reads (trusted-tables Q2-T).
/// Only while no live id names the slot, under `ShapeTable.alloc` (AllocShape, ClearSlot), or in a test's plant.
StoreRecord(slot: u64, rec: ShapeRecord) {
    RawWritePlainWords[ShapeRecord, 10](slot, 0, rec, RecordWords)
}

/// Writes a `T` at `addr`, a segment, free link or owner word this table committed, under `ShapeTable.alloc`.
WriteAt[T: Plain](addr: u64, val: T) {
    RawWrite[T](addr, val)
}

/// The atomic word at `addr`, a word of a slot: its record's, its transitions or its own-key word.
SlotWord(addr: u64): &atomic.Atomic[u64] {
    return RawAtomicU64(addr)
}

/// Reserves a shape table of `max_entries` ids (a power of two, at least one segment) and commits `init_entries`
/// slots; every slot, slot 0 included, starts as the invalid shape.
export ShapeTable.New(max_entries: u32, init_entries: u32): vm.Error!ShapeTable {
    if max_entries < ShapeSegmentSize || !bits.IsPowerOfTwo(u64(max_entries)) {
        fail vm.Misaligned
    }
    if init_entries < 2 || init_entries > max_entries || !bits.IsPowerOfTwo(u64(init_entries)) {
        fail vm.Misaligned
    }
    max_segs := max_entries / ShapeSegmentSize
    segs := try ReserveFor(u64(max_segs) *% Trunc[u64](SizeOf[ShapeSegment]()))
    onerr segs.Release()
    id_state := try ReserveFor(u64(max_entries) *% 4)
    onerr id_state.Release()
    owner_open := try ReserveFor(u64(MaxShapeOwners) *% 4)
    onerr owner_open.Release()
    slots := try vm.TrustedTable[ShapeSlot].New(max_entries, init_entries, FreeShapeSlot)
    return ShapeTable(
        slots: slots,
        segs: segs,
        id_state: id_state,
        owner_open: owner_open,
        max_segs: max_segs,
        alloc: atomic.Spin[ShapeAllocState].New(ShapeAllocState(
            next_seg: 0,
            segs_committed: 0,
            free_committed: 0,
            owners_committed: 0,
            free_seg_head: 0,
            live_segs: 0,
        )),
    )
}

/// Returns the currently published power-of-two committed entry count.
export ShapeTable.CommittedLen(&self): u32 {
    return self.slots.CommittedLen()
}

/// Returns the maximum reserved entry capacity.
export ShapeTable.MaxLen(&self): u32 {
    return self.slots.MaxLen()
}

/// Returns the base address of shape slot 0 in trusted space for generated code (`cx.shape_table`).
export ShapeTable.TableBase(&self): u64 {
    return self.slots.EntryAddr(0)
}

/// Queries OS page commit state for `shape_id`'s slot (tests only).
export ShapeTable.QueryEntryPage(&self, shape_id: u32): native.VmQueryInfo {
    return self.slots.QueryPage(shape_id)
}

/// Returns the slot that `shape_id` masks to, one masked address: a live shape's slot or an invalid one.
export ShapeTable.Ref(&self, shape_id: u32): ShapeRef {
    return ShapeRef(slot: self.slots.EntryAddr(shape_id))
}

/// Returns `shape_id`'s slot only if the id names a live shape exactly: none for a freed id, an unallocated one,
/// or an id past the committed size. For callers that take an id as an argument to change (S11).
export ShapeTable.RefExact(&self, shape_id: u32): ?ShapeRef {
    slot := self.slots.ExactEntryAddr(shape_id) else {
        return none
    }
    r := ShapeRef(slot: slot)
    if !r.IsLive() {
        return none
    }
    return some(r)
}

/// Reads `shape_id`'s immutable record after the mask: an unallocated id reads the invalid shape, and a freed one
/// its last record until the epoch, then the invalid shape.
export ShapeTable.Get(&self, shape_id: u32): ShapeRecord {
    return self.Ref(shape_id).Record()
}

/// A shape's slot in the table. Its field is private, so only the table makes one.
export struct ShapeRef {
    slot: u64
}

/// Reads the immutable record (S1).
export ShapeRef.Record(&self): ShapeRecord {
    return LoadRecord(self.slot)
}

/// The prototype word of this immutable shape. A prototype guard can
/// check direct object links without copying descriptors or transitions.
export ShapeRef.PrototypeWord(&self): u64 {
    // relaxed; same immutable field as LoadRecord
    return RecordWord(self.slot, OffRecPrototype >> 3).Load(atomic.Relaxed)
}

/// The three fields an own-property lookup reads (S13, S14), by two relaxed word loads instead of the whole record:
/// the hot path stays one masked address and its field loads (trusted-tables Q2-T).
export ShapeRef.LookupView(&self): ShapeLookupView {
    // relaxed; as LoadRecord
    w0 := RecordWord(self.slot, 0).Load(atomic.Relaxed)
    // relaxed; as LoadRecord
    wd := RecordWord(self.slot, OffRecDescriptors >> 3).Load(atomic.Relaxed)
    return ShapeLookupView(
        flags: Trunc[u16](w0 >> (Cast[u64](OffRecFlags) << 3)),
        prop_count: Trunc[u16](w0 >> (Cast[u64](OffRecPropCount) << 3)),
        descriptors: DescArray(addr: wd),
    )
}

/// The layout and flags in the first atomic word of a ShapeRecord.
/// Use Record for the prototype, realm or descriptor pointers.
export struct ShapeHeader {
    export instance_type: u16
    export flags: u16
    export inline_cap: u8
    export internal_words: u8
    export prop_count: u16
}

/// As with ShapeRecord, the invalid slot has no instance type.
export ShapeHeader.IsValid(&self): bool {
    return self.instance_type != 0
}

/// Read a masked shape's layout with one load. Like LookupView this
/// reads the immutable fields after publication and retains no pointer.
export ShapeRef.Header(&self): ShapeHeader {
    // relaxed; as LoadRecord
    w := RecordWord(self.slot, 0).Load(atomic.Relaxed)
    return ShapeHeader(
        instance_type: Trunc[u16](w >> (Cast[u64](OffRecInstanceType) << 3)),
        flags: Trunc[u16](w >> (Cast[u64](OffRecFlags) << 3)),
        inline_cap: Trunc[u8](w >> (Cast[u64](OffRecInlineCap) << 3)),
        internal_words: Trunc[u8](w >> (Cast[u64](OffRecInternalWords) << 3)),
        prop_count: Trunc[u16](w >> (Cast[u64](OffRecPropCount) << 3)),
    )
}

/// What an own-property lookup reads of a shape record: its flags, its descriptor count n and its descriptors (S13).
export struct ShapeLookupView {
    export flags: u16
    export prop_count: u16
    export descriptors: DescArray
}

/// The lookup fields of a record already read.
export ShapeRecord.LookupView(&self): ShapeLookupView {
    return ShapeLookupView(flags: self.flags, prop_count: self.prop_count, descriptors: self.descriptors)
}

const OffRecSubspace: int = mem.OffsetOf[ShapeRecord]("realm_subspace")

/// Read the immutable realm subspace without copying descriptors or
/// transition data when checking a cached literal shape.
export ShapeRef.RealmSubspace(&self): u16 {
    // relaxed; the record is immutable after the shape is published.
    w := RecordWord(self.slot, OffRecSubspace >> 3).Load(atomic.Relaxed)
    return Trunc[u16](w >> (Cast[u64](OffRecSubspace & 7) << 3))
}

const OffRecPrototype: int = mem.OffsetOf[ShapeRecord]("prototype")
const OffRecInstanceType: int = mem.OffsetOf[ShapeRecord]("instance_type")
const OffRecInlineCap: int = mem.OffsetOf[ShapeRecord]("inline_cap")
const OffRecInternalWords: int = mem.OffsetOf[ShapeRecord]("internal_words")
const OffRecFlags: int = mem.OffsetOf[ShapeRecord]("flags")
const OffRecPropCount: int = mem.OffsetOf[ShapeRecord]("prop_count")
const OffRecDescriptors: int = mem.OffsetOf[ShapeRecord]("descriptors")

/// Returns true while the slot's id is allocated and not freed.
ShapeRef.IsLive(&self): bool {
    // acquire; pairs with the release store in ShapeTable.AllocShape (the record before the bit), the release
    // FetchAnd in ShapeTable.FreeShape and the release CAS in ShapeRef.PublishOwnKeys
    return (SlotWord(self.slot +% OffSlotOwnKeys).Load(atomic.Acquire) & SlotLive) != 0
}

/// Loads the transitions word with acquire order: 0, an inline edge or a table (S14).
ShapeRef.Transitions(&self): u64 {
    // acquire; pairs with the release stores in ShapeTable.AddTransition and RemoveTransition
    return SlotWord(self.slot +% OffSlotTransitions).Load(atomic.Acquire)
}

ShapeRef.SetTransitions(&self, word: u64) {
    // release; pairs with the acquire load in ShapeRef.Transitions: publishes an edge or a table (the
    // stripe orders writers)
    SlotWord(self.slot +% OffSlotTransitions).Store(word, atomic.Release)
}

/// Returns the shape's own-key table, empty until one is published (S14). A freed shape's table stays readable
/// until the epoch.
export ShapeRef.OwnKeys(&self): OwnKeyTable {
    // acquire; pairs with the release CAS in ShapeRef.PublishOwnKeys
    return OwnKeyTable(addr: SlotWord(self.slot +% OffSlotOwnKeys).Load(atomic.Acquire) & ~SlotLive)
}

/// Publishes `tbl` as the shape's own-key table if none is published yet; false for a shape that is not live (the
/// invalid one included) or a lost race.
export ShapeRef.PublishOwnKeys(&self, tbl: OwnKeyTable): bool {
    if tbl.addr == 0 {
        return false
    }
    // release/acquire; pairs with the acquire load in ShapeRef.OwnKeys: publishes the built table
    return SlotWord(self.slot +% OffSlotOwnKeys).CompareExchange(SlotLive, tbl.addr | SlotLive, atomic.Release, atomic.Acquire).ok
}

ShapeTable.SegmentAddr(&self, seg: u32): u64 {
    return self.segs.Base() +% (u64(seg) *% Trunc[u64](SizeOf[ShapeSegment]()))
}

// Under alloc, this word is a link while free or retired. The live
// interval starts with zero and counts uninterned stress transitions.
// It is outside the immutable shape and requires no additional storage.
ShapeTable.IdStateAddr(&self, id: u32): u64 {
    return self.id_state.Base() +% (u64(id) *% 4)
}

ShapeTable.OwnerOpenAddr(&self, owner: u32): u64 {
    return self.owner_open.Base() +% (u64(owner) *% 4)
}

/// Removes `seg` from `owner`'s singly-linked open-segment list. Under `alloc`.
ShapeTable.UnlinkOpenSegment(&self, owner: u32, seg: u32) {
    target := seg +% 1
    open_addr := self.OwnerOpenAddr(owner)
    head := ReadAt[u32](open_addr)
    if head == 0 {
        return
    }
    if head == target {
        sd := ReadAt[ShapeSegment](self.SegmentAddr(seg))
        WriteAt[u32](open_addr, sd.next_open)
        return
    }
    var prev_seg := head -% 1
    for {
        var psd := ReadAt[ShapeSegment](self.SegmentAddr(prev_seg))
        if psd.next_open == 0 {
            return
        }
        if psd.next_open == target {
            sd := ReadAt[ShapeSegment](self.SegmentAddr(seg))
            psd.next_open = sd.next_open
            WriteAt[ShapeSegment](self.SegmentAddr(prev_seg), psd)
            return
        }
        prev_seg = psd.next_open -% 1
    }
}

/// Recycles an empty segment (zero live and zero retired shapes) onto the segment free list so later owners reuse
/// its 1,024-slot range without exhausting `max_segs`. Under `alloc`.
ShapeTable.RecycleSegment(&self, st: mut ShapeAllocState, seg: u32, seg_addr: u64, sd: mut ShapeSegment) {
    if sd.open == SegmentStateOpen {
        self.UnlinkOpenSegment(sd.owner, seg)
    }
    base := seg *% ShapeSegmentSize
    sd.owner = SegmentFreeOwner
    sd.next_id = if base == 0 { FirstDynamicShapeId } else { base }
    sd.free_head = InvalidShapeId
    sd.retired_head = InvalidShapeId
    sd.next_open = st.free_seg_head
    sd.open = SegmentStateFree
    sd.active_count = 0
    WriteAt[ShapeSegment](seg_addr, *sd)
    st.free_seg_head = seg +% 1
    if st.live_segs > 0 {
        st.live_segs = st.live_segs -% 1
    }
}

/// Claims a recycled or fresh segment for `owner` and makes it the head of its open list. Under `alloc`.
ShapeTable.ClaimSegment(&self, st: mut ShapeAllocState, owner: u32, open_head: u32): vm.Error!u32 {
    if st.free_seg_head != 0 {
        seg := st.free_seg_head -% 1
        seg_addr := self.SegmentAddr(seg)
        old := ReadAt[ShapeSegment](seg_addr)
        st.free_seg_head = old.next_open
        base := seg *% ShapeSegmentSize
        limit := (seg +% 1) *% ShapeSegmentSize
        WriteAt[ShapeSegment](seg_addr, ShapeSegment(
            owner: owner,
            next_id: if base == 0 { FirstDynamicShapeId } else { base },
            limit_id: limit,
            free_head: InvalidShapeId,
            retired_head: InvalidShapeId,
            next_open: open_head,
            open: SegmentStateOpen,
            active_count: 0,
        ))
        st.live_segs = st.live_segs +% 1
        return seg
    }
    seg := st.next_seg
    if seg >= self.max_segs {
        fail OutOfMemory
    }
    seg_bytes := Trunc[u64](SizeOf[ShapeSegment]())
    st.segs_committed = try CommitPrefix(&self.segs, st.segs_committed, u64(seg +% 1) *% seg_bytes)
    limit := (seg +% 1) *% ShapeSegmentSize
    st.free_committed = try CommitPrefix(&self.id_state, st.free_committed, u64(limit) *% 4)
    base := seg *% ShapeSegmentSize
    WriteAt[ShapeSegment](self.SegmentAddr(seg), ShapeSegment(
        owner: owner,
        next_id: if base == 0 { FirstDynamicShapeId } else { base },
        limit_id: limit,
        free_head: InvalidShapeId,
        retired_head: InvalidShapeId,
        next_open: open_head,
        open: SegmentStateOpen,
        active_count: 0,
    ))
    st.next_seg = seg +% 1
    st.live_segs = st.live_segs +% 1
    return seg
}

/// Takes one id from `owner`'s first open segment, claiming a segment when it has none. Under `alloc`.
ShapeTable.TakeId(&self, st: mut ShapeAllocState, owner: u32): vm.Error!u32 {
    if owner >= MaxShapeOwners {
        fail vm.RangeError
    }
    st.owners_committed = try CommitPrefix(&self.owner_open, st.owners_committed, u64(owner +% 1) *% 4)
    open_addr := self.OwnerOpenAddr(owner)
    var head := ReadAt[u32](open_addr)
    if head == 0 {
        head = (try self.ClaimSegment(st, owner, 0)) +% 1
        WriteAt[u32](open_addr, head)
    }
    seg_addr := self.SegmentAddr(head -% 1)
    var sd := ReadAt[ShapeSegment](seg_addr)
    var id := sd.free_head
    if id != InvalidShapeId {
        sd.free_head = ReadAt[u32](self.IdStateAddr(id))
    } else {
        id = sd.next_id
        sd.next_id = id +% 1
    }
    WriteAt[u32](self.IdStateAddr(id), 0)
    sd.active_count = sd.active_count +% 1
    if sd.free_head == InvalidShapeId && sd.next_id >= sd.limit_id {
        // Exhausted: leave the owner's open list until ReleaseRetiredShapes gives it ids back.
        WriteAt[u32](open_addr, sd.next_open)
        sd.next_open = 0
        sd.open = SegmentStateClosed
    }
    WriteAt[ShapeSegment](seg_addr, sd)
    return id
}

/// Rolls back a just-taken `id` if `slots.GrowZeroed()` fails on OOM before publication. Under `alloc`.
ShapeTable.RollbackTakeId(&self, st: mut ShapeAllocState, id: u32) {
    seg := id / ShapeSegmentSize
    seg_addr := self.SegmentAddr(seg)
    var sd := ReadAt[ShapeSegment](seg_addr)
    WriteAt[u32](self.IdStateAddr(id), sd.free_head)
    sd.free_head = id
    if sd.active_count > 0 {
        sd.active_count = sd.active_count -% 1
    }
    if sd.retired_head == InvalidShapeId && sd.active_count == 0 {
        self.RecycleSegment(st, seg, seg_addr, mut sd)
        return
    }
    if sd.open == SegmentStateClosed {
        open_addr := self.OwnerOpenAddr(sd.owner)
        sd.next_open = ReadAt[u32](open_addr)
        sd.open = SegmentStateOpen
        WriteAt[u32](open_addr, seg +% 1)
    }
    WriteAt[ShapeSegment](seg_addr, sd)
}

/// Allocates an id in `rec.owner`'s segments and writes `rec` into its slot with empty transitions and own-key words,
/// growing the table to cover the id. The id is published to other tasks only by the release that
/// hands it on (a transition, a root table insert).
export ShapeTable.AllocShape(&self, rec: ShapeRecord): vm.Error!u32 {
    if !rec.IsValid() {
        fail vm.RangeError
    }
    var g := self.alloc.Lock()
    defer g.Unlock()
    id := try self.TakeId(g.Mut(), rec.owner)
    // The alloc lock makes this task the table's only grower (TrustedTable.Grow, Q3); a free slot is all zero bytes.
    for id >= self.slots.CommittedLen() {
        _ = self.slots.GrowZeroed() else err {
            self.RollbackTakeId(g.Mut(), id)
            fail err
        }
    }
    slot := self.slots.EntryAddr(id)
    StoreRecord(slot, rec)
    // relaxed; the slot is reachable only through the caller's publication of the id
    SlotWord(slot +% OffSlotTransitions).Store(0, atomic.Relaxed)
    // release; pairs with the acquire in ShapeRef.IsLive, so an id RefExact accepts has its record visible
    SlotWord(slot +% OffSlotOwnKeys).Store(SlotLive, atomic.Release)
    return id
}

/// Charge a successful S16 transition to the parent even though it has no
/// lookup edge in the transition table. Never overwrite a retired id's link.
export ShapeTable.NoteFreshChild(&self, parent: u32) {
    var g := self.alloc.Lock()
    defer g.Unlock()
    if self.RefExact(parent).IsSome() {
        addr := self.IdStateAddr(parent)
        n := ReadAt[u32](addr)
        if n < self.MaxLen() {
            WriteAt[u32](addr, n +% 1)
        }
    }
}

/// Number of uninterned children created in this parent's lifetime (S16).
export ShapeTable.FreshChildCount(&self, parent: u32): u32 {
    var g := self.alloc.Lock()
    defer g.Unlock()
    if self.RefExact(parent).IsNone() {
        return 0
    }
    return ReadAt[u32](self.IdStateAddr(parent))
}

/// Frees `shape_id`: it stops being live at once (RefExact), and waits on its segment's retired list, its record still
/// readable, until ReleaseRetiredShapes runs after the quiescence epoch or full collection.
/// Edges that name the shape are the caller's to remove first (`ShapeSpace.FreeShape`).
export ShapeTable.FreeShape(&self, shape_id: u32): bool {
    var g := self.alloc.Lock()
    defer g.Unlock()
    // Checked under the lock, so of two frees of one id only the first retires it.
    r := self.RefExact(shape_id) else {
        return false
    }
    // release; pairs with the acquire in ShapeRef.IsLive. The own-key table stays readable until the epoch
    _ = SlotWord(r.slot +% OffSlotOwnKeys).FetchAnd(~SlotLive, atomic.Release)
    seg_addr := self.SegmentAddr(shape_id / ShapeSegmentSize)
    var sd := ReadAt[ShapeSegment](seg_addr)
    WriteAt[u32](self.IdStateAddr(shape_id), sd.retired_head)
    sd.retired_head = shape_id
    WriteAt[ShapeSegment](seg_addr, sd)
    return true
}

/// Overwrites retired `id`'s slot with a free slot, its own-key table dropped (the store keeps it). Under `alloc`, after
/// the epoch, so no reader holds the id any more.
ShapeTable.ClearSlot(&self, id: u32) {
    slot := self.slots.EntryAddr(id)
    StoreRecord(slot, InvalidShapeRecord)
    // relaxed; the id is not live, and AllocShape's next writes are published with the id
    SlotWord(slot +% OffSlotTransitions).Store(0, atomic.Relaxed)
    // relaxed; as above
    SlotWord(slot +% OffSlotOwnKeys).Store(0, atomic.Relaxed)
}

/// Overwrites every retired id's slot with the invalid shape, moves the id onto its segment's free list, recycles
/// empty segments onto the segment free list, and reopens non-empty segments that gain ids.
export ShapeTable.ReleaseRetiredShapes(&self): u32 {
    var g := self.alloc.Lock()
    defer g.Unlock()
    st := g.Mut()
    var released: u32 = 0
    for seg in 0..st.next_seg {
        seg_addr := self.SegmentAddr(seg)
        var sd := ReadAt[ShapeSegment](seg_addr)
        if sd.retired_head == InvalidShapeId {
            continue
        }
        var cur := sd.retired_head
        for cur != InvalidShapeId {
            self.ClearSlot(cur)
            link := self.IdStateAddr(cur)
            nxt := ReadAt[u32](link)
            WriteAt[u32](link, sd.free_head)
            sd.free_head = cur
            if sd.active_count > 0 {
                sd.active_count = sd.active_count -% 1
            }
            released = released +% 1
            cur = nxt
        }
        sd.retired_head = InvalidShapeId
        if sd.active_count == 0 {
            self.RecycleSegment(st, seg, seg_addr, mut sd)
            continue
        }
        if sd.open == SegmentStateClosed {
            open_addr := self.OwnerOpenAddr(sd.owner)
            sd.next_open = ReadAt[u32](open_addr)
            sd.open = SegmentStateOpen
            WriteAt[u32](open_addr, seg +% 1)
        }
        WriteAt[ShapeSegment](seg_addr, sd)
    }
    return released
}

/// Pops up to `batch.Len()` retired slots under the `ShapeTable.alloc` leaf lock, clears them, recycles empty
/// segments, and snapshots their store/feedback resources for release outside the lock.
ShapeTable.PopRetiredBatch(&self, batch: mut []RetiredSlotResources): int {
    var g := self.alloc.Lock()
    defer g.Unlock()
    st := g.Mut()
    var count: int = 0
    limit := batch.Len()
    for seg in 0..st.next_seg {
        if count >= limit {
            break
        }
        seg_addr := self.SegmentAddr(seg)
        var sd := ReadAt[ShapeSegment](seg_addr)
        if sd.retired_head == InvalidShapeId {
            continue
        }
        var cur := sd.retired_head
        var drained: u32 = 0
        for cur != InvalidShapeId && count < limit {
            slot := self.slots.EntryAddr(cur)
            rec := LoadRecord(slot)
            // relaxed; slot is retired past the epoch and unreachable by concurrent readers
            trans := SlotWord(slot +% OffSlotTransitions).Load(atomic.Relaxed)
            // relaxed; as above
            own := SlotWord(slot +% OffSlotOwnKeys).Load(atomic.Relaxed) & ~SlotLive
            batch[count] = RetiredSlotResources(
                descriptors: rec.descriptors,
                field_feedback: rec.field_feedback,
                transitions: trans,
                own_keys: own,
            )
            count += 1
            self.ClearSlot(cur)
            link := self.IdStateAddr(cur)
            nxt := ReadAt[u32](link)
            WriteAt[u32](link, sd.free_head)
            sd.free_head = cur
            if sd.active_count > 0 {
                sd.active_count = sd.active_count -% 1
            }
            drained = drained +% 1
            cur = nxt
        }
        sd.retired_head = cur
        if sd.retired_head == InvalidShapeId && sd.active_count == 0 {
            self.RecycleSegment(st, seg, seg_addr, mut sd)
        } else if sd.retired_head == InvalidShapeId && drained > 0 && sd.open == SegmentStateClosed {
            open_addr := self.OwnerOpenAddr(sd.owner)
            sd.next_open = ReadAt[u32](open_addr)
            sd.open = SegmentStateOpen
            WriteAt[u32](open_addr, seg +% 1)
            WriteAt[ShapeSegment](seg_addr, sd)
        } else {
            WriteAt[ShapeSegment](seg_addr, sd)
        }
    }
    return count
}

/// Releases retired shapes, recycles empty segments, and reclaims retired descriptor arrays, transition tables,
/// own-key tables, and field-feedback runs outside the `ShapeTable.alloc` leaf lock.
export ShapeTable.ReleaseRetiredShapesWithStore[R: RetiredFeedbackReclaimer](
    &self,
    store: &ShapeStore,
    fb: mut R,
): u32 {
    var total_released: u32 = 0
    var batch: [64]RetiredSlotResources = [
        RetiredSlotResources(descriptors: NoDescArray, field_feedback: 0, transitions: 0, own_keys: 0);
        64
    ]
    for {
        count := self.PopRetiredBatch(mut batch[0..64])
        if count == 0 {
            break
        }
        total_released = total_released +% Trunc[u32](count)
        for i in 0..count {
            item := batch[i]
            if item.transitions != 0 && (item.transitions & InlineEdgeBit) == 0 {
                FreeEdgeTable(store, item.transitions)
            }
            if item.own_keys != 0 {
                OwnKeyTable(addr: item.own_keys).Free(store)
            }
            if !item.descriptors.IsNone() {
                desc_cap := item.descriptors.Cap()
                if item.descriptors.Release(store) && item.field_feedback != 0 {
                    fb.FreeFeedbackRun(item.field_feedback, desc_cap)
                }
            }
        }
    }
    return total_released
}

/// Returns the high-water segment count ever initialized in this table (live + recycled free segments).
export ShapeTable.SegmentCount(&self): u32 {
    var g := self.alloc.Lock()
    defer g.Unlock()
    return g.Ref().next_seg
}

/// Returns the number of currently owned (live, non-recycled) 1,024-slot segments in this table.
export ShapeTable.LiveSegmentCount(&self): u32 {
    var g := self.alloc.Lock()
    defer g.Unlock()
    return g.Ref().live_segs
}

/// Returns the owner of the segment holding `shape_id`, or none if no live segment holds it (VH B2).
export ShapeTable.SegmentOwner(&self, shape_id: u32): ?u32 {
    seg := shape_id / ShapeSegmentSize
    var g := self.alloc.Lock()
    defer g.Unlock()
    if seg >= g.Ref().next_seg {
        return none
    }
    owner := ReadAt[ShapeSegment](self.SegmentAddr(seg)).owner
    if owner == SegmentFreeOwner {
        return none
    }
    return some(owner)
}

/// Returns the opaque context word that VerifyHooks entries receive while `self` stays live and in place.
export ShapeTable.VerifyCtx(&self): uint {
    return raw.Addr(raw.Of(self))
}

/// Reads `shape_id`'s record through a VerifyHooks context word; 0 reads the invalid shape.
export VerifyReadShape(ctx: uint, shape_id: u32): ShapeRecord {
    // OCT: a forged nonzero `ctx` is decoded as a table until typed hook entries replace the context word.
    if ctx == 0 {
        return InvalidShapeRecord
    }
    return RawContextRef[ShapeTable](ctx).Get(shape_id)
}

/// What the object-side checks behind `VerifyHooks.check_object` read: the cage, the block
/// table and the shape table. `octavian` keeps one in place for the cluster's life and installs `Ctx()` as the hooks'
/// context word; `VerifyContextShapes` turns it back into the shape hooks' own context word.
export view struct VerifyContext {
    c: &cage.Cage
    bt: &BlockTable
    shapes: &ShapeTable
}

/// A context over the cluster's cage, block table and shape table.
export VerifyContext.New(c: &cage.Cage, bt: &BlockTable, shapes: &ShapeTable): VerifyContext from c, bt, shapes {
    return VerifyContext(c: c, bt: bt, shapes: shapes)
}

/// The opaque context word naming this context, valid while it stays live and in place.
export VerifyContext.Ctx(&self): uint {
    return raw.Addr(raw.Of(self))
}

/// The context a nonzero `VerifyContext.Ctx()` word names.
ContextAt(ctx: uint): &VerifyContext {
    // OCT: a forged nonzero `ctx` is decoded as a context until typed hook entries replace the context word.
    return RawContextRef[VerifyContext](ctx)
}

/// Runs `check` on cell `cell` with the cage and block table a `VerifyContext.Ctx()` word names: the decoder
/// that lets object-side checks keep their (cage, block table, cell) signature behind `check_object`. A zero
/// context runs nothing and passes.
export VerifyCheckCell(ctx: uint, cell: u32, check: fn(&cage.Cage, &BlockTable, u32): u32): u32 {
    // OCT: decodes its caller's word through ContextAt.
    if ctx == 0 {
        return cx.CheckPassed
    }
    v := ContextAt(ctx)
    return check(v.c, v.bt, cell)
}

/// The shape hooks' context word (`ShapeTable.VerifyCtx`) of the context a `VerifyContext.Ctx()` word names, 0 for a
/// zero context, so `VerifyReadShape` and the hooks built on it serve the same hooks block.
export VerifyContextShapes(ctx: uint): uint {
    // OCT: decodes its caller's word through ContextAt.
    if ctx == 0 {
        return 0
    }
    return ContextAt(ctx).shapes.VerifyCtx()
}

/// Overwrites `shape_id`'s flags to plant a checksum violation for tests; refused in Release builds.
export ShapeTable.PlantFlagsForTest(&self, shape_id: u32, bad_flags: u16): bool {
    if build.Profile == build.ProfileKind.Release {
        return false
    }
    r := self.RefExact(shape_id) else {
        return false
    }
    var rec := r.Record()
    rec.flags = bad_flags
    StoreRecord(r.slot, rec)
    return true
}

/// Releases the table's reservations.
export ShapeTable.Release(self) {
    ShapeTable(slots, segs, id_state, owner_open, max_segs, alloc) := self
    _ = max_segs
    _ = alloc
    slots.Release()
    owner_open.Release()
    id_state.Release()
    segs.Release()
}

/// Packs a TrustedSpace PageRun into one word (start page low, page count high).
PackPageRun(run: PageRun): u64 {
    return u64(run.p_start) | (u64(run.p_count) << 32)
}

UnpackPageRun(ts: &TrustedSpace, packed: u64): PageRun {
    start_page := Trunc[u32](packed & 0xFFFF_FFFF)
    off := u64(start_page) *% PageSize
    return PageRun(
        p_start: start_page,
        p_count: Trunc[u32](packed >> 32),
        p_offset: off,
        p_addr: ts.Base() +% off,
    )
}

/// Atomic publication slot for a TrustedSpace PageRun supporting lock-free acquire loads and
/// release/acquire CAS swaps without exposing raw PageRun forging to safe code outside the perimeter.
export view struct AtomicPageRun {
    packed: atomic.Atomic[u64]
}

/// Returns an empty AtomicPageRun slot (no published PageRun).
export AtomicPageRun.New(): AtomicPageRun {
    return AtomicPageRun(packed: atomic.Atomic[u64].New(0))
}

/// Returns true iff no PageRun is currently published in this slot.
export AtomicPageRun.IsEmpty(&self): bool {
    // acquire; pairs with the release CAS in AtomicPageRun.CompareExchange
    return self.packed.Load(atomic.Acquire) == 0
}

/// Returns an opaque identity token for the currently published PageRun (0 if empty).
/// One-way only: safe code cannot reconstruct a PageRun from this token (SX4).
export AtomicPageRun.Tag(&self): u64 {
    // acquire; pairs with the release CAS in AtomicPageRun.CompareExchange
    return self.packed.Load(atomic.Acquire)
}

/// Lock-free acquire load of the published PageRun inside `ts`, or none if empty.
export AtomicPageRun.Load(&self, ts: &TrustedSpace): ?PageRun {
    // acquire; pairs with the release CAS in AtomicPageRun.CompareExchange
    raw_packed := self.packed.Load(atomic.Acquire)
    if raw_packed == 0 {
        return none
    }
    return some(UnpackPageRun(ts, raw_packed))
}

/// Atomically replaces `expected` (none for empty) with `desired` via release/acquire CAS.
export AtomicPageRun.CompareExchange(&self, expected: ?PageRun, desired: PageRun): bool {
    if desired.p_count == 0 {
        return false
    }
    exp_packed := if e := expected { PackPageRun(e) } else { 0 }
    // release/acquire; pairs with the acquire in AtomicPageRun.Load
    res := self.packed.CompareExchange(exp_packed, PackPageRun(desired), atomic.Release, atomic.Acquire)
    return res.ok
}
