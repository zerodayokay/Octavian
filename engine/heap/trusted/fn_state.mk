// Why: each compiled or bytecode function needs a trusted-space record holding its verified immutable bytecode image pointer without exposing unverified images.
// What: FnStateSlotBytes, ImageRef, FnState, TrustedImage, FnStateTable, and VerifyCap.
// How: stores 32-byte slots via a masked TrustedTable pointing to copied images in ClusterTrustedAlloc; only the owning VerifyCap can read unverified images or set the verified bit.

import oct_platform.vm
import std.atomic

/// Bytes per function state record slot: the first word is the state word, and the remainder reserves
/// space for feedback-table pointer, tier state, and thresholds so two records share a cache line.
/// Growing the record changes no index arithmetic.
export const FnStateSlotBytes: u64 = 32

/// log2(FnStateSlotBytes).
const SlotShift: u64 = 5

/// State word bit: Verify passed over the image the word names (LB7). Only VerifyCap.SetVerified sets it.
const StateVerified: u64 = 1

/// State word bit: the slot holds a live record. A retired slot keeps its image with this bit clear.
const StateLive: u64 = 2

/// The low state bits; the rest of the word is the image's address, which is 8-byte aligned.
const StateBits: u64 = 7

/// Bytes before an image in its trusted block: the image's length (u64), so the block is freed with the size it
/// was allocated with and the image starts 8-aligned.
const ImagePrefixBytes: u64 = 8

/// A function state record's code pointer: the address of the trusted-space image of the function's whole
/// code record, laid out by `oct_front.lumen`'s image writer, or null for a body not built
/// yet. This module only copies the bytes. A token: its field is private, so only this
/// module makes one, and an image is never freed or reused while its table lives, so a token names one image.
export struct ImageRef {
    address: u64
}

/// The null code pointer.
const NoImage: ImageRef = ImageRef(address: 0)

/// Returns true for the null code pointer.
export ImageRef.IsNull(&self): bool {
    return self.address == 0
}

/// Returns the image's address (0 for null). Ray adds `oct_front.lumen`'s instruction offset to it for `cx.code`
/// module constructs one.
export ImageRef.Addr(&self): uint {
    return Trunc[uint](self.address)
}

/// One function state record as a reader sees it: the code pointer and the verified bit.
export struct FnState {
    word: u64
}

/// Returns the code pointer, null for a body not built yet. Not exported: a reader outside this module
/// reaches an image only through `FnStateTable.Verified`, or through the table's VerifyCap before it is verified.
FnState.Image(&self): ImageRef {
    return ImageRef(address: self.word & ~StateBits)
}

/// Returns true iff the record names an image: false for a body not built yet.
export FnState.HasImage(&self): bool {
    return (self.word & ~StateBits) != 0
}

/// Returns true iff Verify passed over the image this record names (LB7). Clear on a new record.
export FnState.IsVerified(&self): bool {
    return (self.word & StateVerified) != 0
}

/// A live record's image and its bytes: a verified one for Ray and the tiers (`FnStateTable.Verified`), or one not
/// verified yet for the verifier, through the table's VerifyCap. The bytes stay valid while the table is
/// borrowed: an image is freed only by FreeImages, which needs the table mutably.
export view struct TrustedImage {
    image: ImageRef
    data: []u8
}

/// Returns the code pointer the bytes were read through, the token VerifyCap.SetVerified compares.
export TrustedImage.Ref(&self): ImageRef {
    return self.image
}

/// Returns the image's bytes in trusted space.
export TrustedImage.Bytes(&self): []u8 from self {
    return self.data
}

/// The cluster's function state records, one per Lumen function, at its function index:
/// the index of its code-table function entry. The code table owns the indexes and this table
/// owns none: it lives inside `CodeTable`, whose code lock serializes every change below. Records are reached only
/// through `ptrs`, the `TrustedTable` every lookup masks; a free entry names the invalid slot at
/// `base`, whose state word is 0, and index i's slot is `base + 32 * (i + 1)`.
export linear view struct FnStateTable {
    ptrs: vm.TrustedTable[u64]
    slots: vm.Reservation
    base: u64
    slots_committed: u64
    // The table's one VerifyCap was minted; only ReleaseWithCap, which takes it back, releases the table.
    capped: bool
}

/// The right to set the verified bit of one table's records, and to read their images before they are verified
/// capability. The root takes it with the table (`CodeTable.NewWithVerifyCap`) and hands it to the verifier.
/// VerifyAndPublish alone, so holding `&FnStateTable` or `&CodeTable` sets no bit. Linear with a private field, so
/// no other module builds, takes apart or zero-fills one (E0204, E0701). Bound to its table by construction: it
/// holds the base of the table's slot reservation, which no other live table shares, and the table is released
/// only with it (`ReleaseWithCap`), so a token never outlives its table to meet a later one at the same address.
export linear struct VerifyCap {
    base: u64
}

/// The state word at `slot`, an aligned slot of this table's committed prefix.
StateWord(slot: u64): &atomic.Atomic[u64] {
    return RawAtomicU64(slot)
}

/// Reserves room for `max_entries` records, the code table's maximum, and commits `init_entries` pointer entries
/// and the invalid slot.
FnStateTable.New(max_entries: u32, init_entries: u32): vm.Error!FnStateTable {
    slots := try ReserveFor((u64(max_entries) +% 1) << SlotShift)
    onerr slots.Release()
    committed := try CommitPrefix(&slots, 0, FnStateSlotBytes)
    base := slots.Base()
    ptrs := try vm.TrustedTable[u64].New(max_entries, init_entries, base)
    return FnStateTable(ptrs: ptrs, slots: slots, base: base, slots_committed: committed, capped: false)
}

/// Mints the table's one VerifyCap, only from a CodeTable constructor that returns it to the root.
FnStateTable.MintCap(mut self): VerifyCap {
    self.capped = true
    return VerifyCap(base: self.base)
}

/// Returns true iff `cap` is this table's own.
FnStateTable.Owns(&self, cap: &VerifyCap): bool {
    return cap.base == self.base
}

/// Index `fn_index`'s own slot.
FnStateTable.SlotOf(&self, fn_index: u32): u64 {
    return self.base +% ((u64(fn_index) +% 1) << SlotShift)
}

/// Returns `fn_index`'s slot if its entry names it; none for a free entry or a masked alias. The code table masks
/// the same index with its own committed size, so answering for an alias could pair one function's A and R with
/// another function's code: only the exact index's record answers.
FnStateTable.ExactSlot(&self, fn_index: u32): ?u64 {
    slot := self.ptrs.Get(fn_index)
    if slot != self.SlotOf(fn_index) {
        return none
    }
    return some(slot)
}

/// Reads `fn_index`'s record, lock-free: one masked `TrustedTable.Get` and one acquire load.
/// entry, return and reload). None for an index with no live record, a free or retired one, or a masked alias.
export FnStateTable.Get(&self, fn_index: u32): ?FnState {
    slot := self.ExactSlot(fn_index) else {
        return none
    }
    // acquire; pairs with the release store in Install and the release CAS in VerifyCap.SetVerified, so the
    // image's bytes are visible to a reader that sees the word
    word := StateWord(slot).Load(atomic.Acquire)
    if (word & StateLive) == 0 {
        return none
    }
    return some(FnState(word: word))
}

/// The bytes of `image`, a non-null image copied for this table and not freed.
FnStateTable.ImageBytes(&self, image: ImageRef): []u8 from self {
    n := RawRead[u64](image.address -% ImagePrefixBytes)
    return RawSliceBytes[FnStateTable](self, image.address, Cast[int](n))
}

/// Returns `fn_index`'s image and its bytes iff Verify passed over them (LB7): Ray's and every tier's one read of
/// a function's code. One masked `TrustedTable.Get`, one acquire load whose word carries the live and the verified
/// bits with the image, and the image's length: an unverified, retired or absent record is never returned.
export FnStateTable.Verified(&self, fn_index: u32): ?TrustedImage from self {
    slot := self.ExactSlot(fn_index) else {
        return none
    }
    // acquire; pairs with the release store in Install, whose release sequence the CAS in VerifyCap.SetVerified
    // continues, so a reader that sees the verified word sees the image's bytes
    word := StateWord(slot).Load(atomic.Acquire)
    if (word & (StateLive | StateVerified)) != (StateLive | StateVerified) {
        return none
    }
    // SetVerified never sets the bit on a null image, so a verified word names one.
    image := ImageRef(address: word & ~StateBits)
    return some(TrustedImage(image: image, data: self.ImageBytes(image)))
}

/// Returns `fn_index`'s image and its bytes, verified or not, the input of lumen/verify's VerifyAndPublish; none
/// for another table's `states`, no live record or a body not built yet.
export VerifyCap.Image(&self, states: &FnStateTable, fn_index: u32): ?TrustedImage from states {
    if !states.Owns(self) {
        return none
    }
    st := states.Get(fn_index) else {
        return none
    }
    image := st.Image()
    if image.IsNull() {
        return none
    }
    return some(TrustedImage(image: image, data: states.ImageBytes(image)))
}

/// Sets `fn_index`'s verified bit if `states` is this token's table and its live record still names `image`
/// Store called after bytecode verification passes over `image`'s bytes. The
/// token is the fence (only its holder sets a bit, and only in its own table); the compare-and-swap with the live
/// record is the race guard (an image is never freed or reused while the table lives, so `image` names those bytes
/// and only them). False for another table, a null image, no live record or another image; true if the bit is set
/// on return.
export VerifyCap.SetVerified(&self, states: &FnStateTable, fn_index: u32, image: ImageRef): bool {
    if !states.Owns(self) || image.IsNull() {
        return false
    }
    slot := states.ExactSlot(fn_index) else {
        return false
    }
    want := image.address | StateLive
    // release; pairs with the acquire loads in Get and Verified. relaxed on failure: only the value read is compared
    res := StateWord(slot).CompareExchange(want, want | StateVerified, atomic.Release, atomic.Relaxed)
    return res.ok || res.value == (want | StateVerified)
}

/// Makes `fn_index`'s record naming `image`, the verified bit clear, committing its pointer entry and slot first;
/// under the code lock, with the function entry at the same index. RangeError if the slot was ever
/// used: the code table never hands an index out twice.
FnStateTable.Install(mut self, fn_index: u32, image: ImageRef): vm.Error!void {
    for fn_index >= self.ptrs.CommittedLen() {
        _ = try self.ptrs.Grow(self.base)
    }
    slot := self.SlotOf(fn_index)
    self.slots_committed = try CommitPrefix(&self.slots, self.slots_committed, slot -% self.base +% FnStateSlotBytes)
    // relaxed; only the code lock's holder writes a slot's word other than the verified bit
    if StateWord(slot).Load(atomic.Relaxed) != 0 {
        fail vm.RangeError
    }
    // release; pairs with the acquire loads in Get and Verified, so a reader that sees the word sees the image's bytes
    StateWord(slot).Store(image.address | StateLive, atomic.Release)
    _ = self.ptrs.Set(fn_index, slot)
}

/// Retires `fn_index`'s record with its function entry: the entry names the invalid slot at once, so the index
/// reads as no record, and the slot keeps the image, neither live nor verified, until FreeImages; neither the
/// index nor the image is reused before the cluster quiescence epoch. Under the code
/// lock. False if the index named no record.
FnStateTable.Retire(mut self, fn_index: u32): bool {
    slot := self.ExactSlot(fn_index) else {
        return false
    }
    _ = self.ptrs.Set(fn_index, self.base)
    // relaxed; only the code lock's holder changes the image part of the word
    image := StateWord(slot).Load(atomic.Relaxed) & ~StateBits
    // relaxed; pairs with nothing: a reader still holding the slot sees the old record or none, and the image stays
    // allocated. It overwrites a racing VerifyCap.SetVerified's bit, so the final word is the bare image either way
    StateWord(slot).Store(image, atomic.Relaxed)
    return true
}

/// Copies `image` into a fresh 8-aligned block of `store`, behind its length. Outside the code lock: the
/// allocator's leaf locks are never taken under it (CS18).
CopyImage(store: &ClusterTrustedAlloc, image: []u8): OutOfMemory!ImageRef {
    n := image.Len()
    block := try store.AllocBytes(ImagePrefixBytes +% Cast[u64](n), 8)
    RawWrite[u64](block, Cast[u64](n))
    RawCopyBytes(block +% ImagePrefixBytes, image)
    return ImageRef(address: block +% ImagePrefixBytes)
}

/// Frees `image`, a non-null image of this table that no record names any more, back to `store`.
FnStateTable.FreeImage(&self, store: &ClusterTrustedAlloc, image: ImageRef) {
    n := self.ImageBytes(image).Len()
    _ = store.FreeBytes(image.address -% ImagePrefixBytes, ImagePrefixBytes +% Cast[u64](n), 8)
}

/// Frees every image the table holds, live or retired, back to `store`, and leaves every index with no record:
/// the cluster's step before release, when no frame can run any of them (CT8.5). Returns the images freed.
FnStateTable.FreeImages(mut self, store: &ClusterTrustedAlloc): u32 {
    var freed: u32 = 0
    end := self.base +% self.slots_committed
    var slot := self.base +% FnStateSlotBytes
    for slot < end {
        // relaxed; the table is held mutably, so nothing reads it meanwhile
        image := StateWord(slot).Swap(0, atomic.Relaxed) & ~StateBits
        if image != 0 {
            self.FreeImage(store, ImageRef(address: image))
            freed = freed +% 1
        }
        slot = slot +% FnStateSlotBytes
    }
    return freed
}

/// Releases the table's reservations; FreeImages has freed its images. For a table with no VerifyCap.
FnStateTable.Release(self) {
    // CodeTable.Release's tables were made by CodeTable.New, which mints no token.
    // INVARIANT LB7: a capped table is released only by ReleaseWithCap, so its token never outlives its reservation.
    Assert(!self.capped)
    self.ReleaseSlots()
}

/// Releases the table with its VerifyCap, which ends here; FreeImages has freed its images.
FnStateTable.ReleaseWithCap(self, cap: VerifyCap) {
    VerifyCap(base) := cap
    // INVARIANT LB7: a table mints one token, holding its base, and the root returns it with that table.
    Assert(self.capped && base == self.base)
    self.ReleaseSlots()
}

/// Releases the pointer table and the slot reservation.
FnStateTable.ReleaseSlots(self) {
    FnStateTable(ptrs, slots, base, slots_committed, capped) := self
    _ = base
    _ = slots_committed
    _ = capped
    ptrs.Release()
    slots.Release()
}
