// Why: each shape's descriptor array needs per-field representation feedback bytes stored lock-free for inline caches and JIT specialization.
// What: NoFeedbackRun, MaxFeedbackEntries, FeedbackBytes (New, AllocRun, FreeRun, LiveRuns, CommittedLen, Read, NeedsGeneralize, ReadForWriter, Publish, Release), and ShapeSpace.Feedback.
// How: allocates runs from a grow-in-place TrustedTable[u8] with power-of-two size-class free bins and monotonic atomic bit-OR publication.

import oct_base.bits
import oct_heap.trusted
import oct_platform.vm
import std.atomic
import std.build

/// A shape's field-feedback index when it has no descriptors: no run (S17). Runs start at 1.
export const NoFeedbackRun: u32 = 0

/// Most entries the cluster's field-feedback bytes reserve (a target): one byte each, committed as runs are taken.
export const MaxFeedbackEntries: u32 = 1 << 24

/// Entries committed when the bytes are made.
const InitFeedbackEntries: u32 = 4096

/// Power-of-two size-class bins for recycled runs: `2^2` (4) through `2^18` (262,144) bytes.
/// Each free run is >= 4 bytes, so its intrusive next-free index fits in its first 4 bytes in place (zero extra
/// allocation and zero `unsafe`).
const FeedbackBinCount: int = 17

/// Allocator state guarded by `FeedbackBytes.alloc`.
struct FeedbackAllocState {
    next_run: u32
    free_heads: [FeedbackBinCount]u32
    live_runs: u32
}

/// Returns the bin index for a recyclable power-of-two run length `len` in `[4, 2^18]`, or none.
FeedbackBinFor(len: u32): ?int {
    if len < 4 || !bits.IsPowerOfTwo(u64(len)) {
        return none
    }
    var cls: int = 0
    var sz: u32 = 4
    for sz < len && cls < FeedbackBinCount {
        sz = sz << 1
        cls += 1
    }
    if sz != len || cls >= FeedbackBinCount {
        return none
    }
    return some(cls)
}

/// The bytes of the cluster's field-feedback table: one per (shape run, descriptor
/// index), shared by every agent, in trusted space, reserved whole so no reader sees them move. Each byte is a set of
/// `oct_object.protector`'s Feedback bits, only ever added to while live. A shape takes a run the capacity of its
/// descriptor array when the array is made, and a shape that shares the array shares the run (S13), so an append's
/// entry is already there. When the last shape referencing a descriptor array retires past the epoch, its run is
/// zeroed and returned to its size-class free list for reuse. Readers take no lock; the one writer of an entry is
/// protector's `Generalize`, which owns S17's order and stores through Publish.
export linear view struct FeedbackBytes {
    bytes: vm.TrustedTable[u8]
    /// Bump cursor and per-size-class free lists, under the lock that also serializes the table's growth.
    // lock field-feedback run allocator
    alloc: atomic.Spin[FeedbackAllocState]
}

/// Creates empty bytes, every entry 0: no store seen.
export FeedbackBytes.New(): vm.Error!FeedbackBytes {
    bytes := try vm.TrustedTable[u8].New(MaxFeedbackEntries, InitFeedbackEntries, 0)
    return FeedbackBytes(
        bytes: bytes,
        alloc: atomic.Spin[FeedbackAllocState].New(FeedbackAllocState(
            next_run: NoFeedbackRun +% 1,
            free_heads: [NoFeedbackRun; FeedbackBinCount],
            live_runs: 0,
        )),
    )
}

/// Takes a run of `len` entries, all 0, and returns its first index (never NoFeedbackRun). OutOfMemory past the
/// reservation.
export FeedbackBytes.AllocRun(&self, len: u32): vm.Error!u32 {
    var g := self.alloc.Lock()
    defer g.Unlock()
    st := g.Mut()
    if cls := FeedbackBinFor(len) {
        head := st.free_heads[cls]
        if head != NoFeedbackRun {
            b0 := u32(self.bytes.Get(head))
            b1 := u32(self.bytes.Get(head +% 1))
            b2 := u32(self.bytes.Get(head +% 2))
            b3 := u32(self.bytes.Get(head +% 3))
            nxt := b0 | (b1 << 8) | (b2 << 16) | (b3 << 24)
            _ = self.bytes.Set(head, 0)
            _ = self.bytes.Set(head +% 1, 0)
            _ = self.bytes.Set(head +% 2, 0)
            _ = self.bytes.Set(head +% 3, 0)
            st.free_heads[cls] = nxt
            st.live_runs = st.live_runs +% 1
            return head
        }
    }
    base := st.next_run
    end := base +% len
    if end < base || end > MaxFeedbackEntries {
        fail OutOfMemory
    }
    for end > self.bytes.CommittedLen() {
        _ = try self.bytes.GrowZeroed()
    }
    st.next_run = end
    st.live_runs = st.live_runs +% 1
    return base
}

/// Returns a retired run of `len` entries starting at `base` to its size-class free list after clearing its feedback
/// bits. Safe to call only after the last shape referencing the run has passed epoch reclamation.
export FeedbackBytes.FreeRun(&self, base: u32, len: u32) {
    if base == NoFeedbackRun || len == 0 {
        return
    }
    var g := self.alloc.Lock()
    defer g.Unlock()
    st := g.Mut()
    if st.live_runs > 0 {
        st.live_runs = st.live_runs -% 1
    }
    if cls := FeedbackBinFor(len) {
        end := base +% len
        if end > base && end <= self.bytes.CommittedLen() {
            prev := st.free_heads[cls]
            _ = self.bytes.Set(base, Trunc[u8](prev))
            _ = self.bytes.Set(base +% 1, Trunc[u8](prev >> 8))
            _ = self.bytes.Set(base +% 2, Trunc[u8](prev >> 16))
            _ = self.bytes.Set(base +% 3, Trunc[u8](prev >> 24))
            var idx := base +% 4
            for idx < end {
                _ = self.bytes.Set(idx, 0)
                idx = idx +% 1
            }
            st.free_heads[cls] = base
        }
    }
}

/// Returns the number of live (allocated and not freed) feedback runs.
export FeedbackBytes.LiveRuns(&self): u32 {
    var g := self.alloc.Lock()
    defer g.Unlock()
    return g.Ref().live_runs
}

/// Adapter letting `ShapeTable.ReleaseRetiredShapesWithStore` reclaim feedback runs without violating layer order.
view struct FeedbackReclaimer {
    fb: &FeedbackBytes
}

impl trusted.RetiredFeedbackReclaimer for FeedbackReclaimer {
    FreeFeedbackRun(mut self, base: u32, len: u32) {
        self.fb.FreeRun(base, len)
    }
}

/// Returns the committed entry count: every index of every run taken is below it.
export FeedbackBytes.CommittedLen(&self): u32 {
    return self.bytes.CommittedLen()
}

/// Reads entry `index` with acquire order (S17): a store path that finds the entry already holds its bits, and so
/// skips the runtime call, also sees every dependency byte the call that generalized it set first.
export FeedbackBytes.Read(&self, index: u32): u8 {
    v := self.bytes.Get(index)
    // acquire; pairs with the release fence in Publish, the relaxed load above being the one that saw its store
    atomic.Fence(atomic.Acquire)
    return v
}

/// True when a store of `bits` into entry `index` must take the generalizing runtime call (S17's fast-path test).
export FeedbackBytes.NeedsGeneralize(&self, index: u32, bits: u8): bool {
    cur := self.Read(index)
    return (cur | bits) != cur
}

/// Reads entry `index` with no ordering, for its one writer, which serializes under the code lock (S17).
export FeedbackBytes.ReadForWriter(&self, index: u32): u8 {
    return self.bytes.Get(index)
}

/// Stores `value` into entry `index` with release order: every write before it, the dependency bytes of S17's step 1
/// included, is visible to a Read that sees it. False for an index past the committed table or a non-monotonic
/// update (LB6: lattice words only gain bits).
export FeedbackBytes.Publish(&self, index: u32, value: u8): bool {
    if index >= self.bytes.CommittedLen() {
        return false
    }
    prev := self.bytes.Get(index)
    if build.Profile != build.ProfileKind.Release {
        // INVARIANT LB6: lattice and ledger words only gain bits; a bit once set is never cleared.
        Assert((prev & ~value) == 0)
    }
    if (prev & ~value) != 0 {
        return false
    }
    // release; pairs with the acquire fence in Read
    atomic.Fence(atomic.Release)
    return self.bytes.Set(index, value)
}

/// Releases the reservation.
export FeedbackBytes.Release(self) {
    FeedbackBytes(bytes, alloc) := self
    _ = alloc
    bytes.Release()
}

/// The field-feedback index of a shape whose descriptor array is `descs`, reached from `parent` (S17): the parent's run
/// when it shares the parent's array, none without descriptors, else a fresh run the capacity of the new array.
ShapeSpace.FeedbackRunFor(&self, parent: &trusted.ShapeRecord, descs: trusted.DescArray): vm.Error!u32 {
    if descs.IsNone() {
        return NoFeedbackRun
    }
    if descs.Token() == parent.descriptors.Token() {
        return parent.field_feedback
    }
    return try self.feedback_bytes.AllocRun(descs.Cap())
}

/// Returns the cluster's field-feedback bytes (S17).
export ShapeSpace.Feedback(&self): &FeedbackBytes from self {
    return &self.feedback_bytes
}
