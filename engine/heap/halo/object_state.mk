// Why: per-agent object caches and hash-generator state need constant-time trusted-space storage accessible via Cx.object_state.
// What: AgentObjectState, CursorCacheEntries, NumKeyCacheEntries, AgentObjectStateBytes, and field offset constants.
// How: allocates a single 5152-byte TrustedRecord holding the agent's root-shape table pointer, transition overlay pointer, PRNG seed/counter words, 64-entry string cursor cache, and 256-entry number-key cache.

import cx
import trusted

/// Number of entries in the per-agent string UTF-16/UTF-8 cursor cache.
export const CursorCacheEntries: u32 = 64

/// Number of entries in the per-agent number-to-string key cache.
export const NumKeyCacheEntries: u32 = 256

/// Byte offset of root shape table pointer inside agent object-state record.
export const OffStateRootShapeTable: u64 = 0

/// Byte offset of transition overlay pointer inside agent object-state record.
export const OffStateTransitionOverlay: u64 = 8

/// Byte offset of the identity-hash PRNG seed word inside agent object-state record.
/// `oct_object.cell`'s `AgentHashGen` keeps the seed here and draws through `oct_base.hash`.
export const OffStatePrngS0: u64 = 16

/// Byte offset of the identity-hash PRNG counter word inside agent object-state record.
export const OffStatePrngS1: u64 = 24

/// Byte offset of the 64-entry string cursor cache inside agent object-state record.
export const OffStateCursorCache: u64 = 32

/// Byte offset of the 256-entry number-key cache inside agent object-state record. An entry is two words:
/// a Number's canonical double bits (V1), then the named key of its ToString: the atom's cage index in the low half and
/// the atom's HS1 hash in the high half (`oct_object.prop`, whose hit rebuilds the key from the entry alone). An empty
/// entry is (0, 0); bits 0 are +0, an array index, never looked up.
export const OffStateNumKeyCache: u64 = 1056

/// Number of entries in the small-integer string cache: the Strings of 0 to `SmallIntStringEntries - 1` (I4;
/// equal to `oct_base.num.SmallIntCount`, whose compile-time digit table fills it).
export const SmallIntStringEntries: u32 = 1024

/// Byte offset of the small-integer string cache inside the agent object-state record: one word per
/// integer `v`, the String word of ToString(v) (an atom, interned on the first use, T14), or 0 until then. Right after
/// the number-key cache (`OffStateNumKeyCache` + 256 entries of 16 bytes).
export const OffStateSmallIntStrings: u64 = 5152

/// Bytes of one small-integer string cache entry (one value word).
const SmallIntStringEntryBytes: u64 = 8

/// Total byte size of the agent object-state record allocated in trusted space: the small-integer string
/// cache ends it.
export const AgentObjectStateBytes: u64 = OffStateSmallIntStrings + u64(SmallIntStringEntries) * SmallIntStringEntryBytes

/// Linear handle to an agent's trusted-space object-state record (`Cx.object_state`).
/// Holds per-agent root shapes, transition overlay, identity-hash PRNG state,
/// T13 64-entry string cursor cache, and PR1 256-entry number-key cache. Every word is read and written in O(1)
/// through the record's `trusted.TrustedRecord` (objects-core P8). 100% safe Mk.
export linear view struct AgentObjectState {
    alloc: &trusted.AgentTrustedAlloc
    rec: trusted.TrustedRecord
    offset_u32: u32
}

/// Allocates the agent object-state record in trusted space and stores its nonzero 32-bit offset in `agent_cx.object_state`.
/// HS3's two words start as (`hash_seed`, `hash_counter`); `oct_object.cell.AgentHashGen.New` seeds them for real.
export AgentObjectState.New(
    alloc: &trusted.AgentTrustedAlloc,
    ts_base: u64,
    hash_seed: u64,
    hash_counter: u64,
    agent_cx: mut cx.Cx,
): OutOfMemory!AgentObjectState from alloc {
    var rec := try alloc.AllocRecord(AgentObjectStateBytes)
    if rec.Addr() <= ts_base {
        // A record at the trusted space's base would give `Cx.object_state` 0: take the next block while this one is
        // still live, so the two differ, then free this one; only the kept record's offset must be nonzero.
        next := alloc.AllocRecord(AgentObjectStateBytes) else err {
            _ = alloc.FreeRecord(rec)
            fail err
        }
        _ = alloc.FreeRecord(rec)
        rec = next
    }
    off64 := rec.Addr() -% ts_base
    if rec.Addr() <= ts_base || off64 > 0xFFFF_FFFF {
        _ = alloc.FreeRecord(rec)
        fail OutOfMemory
    }
    _ = rec.Store(OffStatePrngS0, hash_seed)
    _ = rec.Store(OffStatePrngS1, hash_counter)
    off32 := Trunc[u32](off64)
    agent_cx.object_state = off32
    return AgentObjectState(alloc: alloc, rec: rec, offset_u32: off32)
}

/// Returns the nonzero 32-bit trusted-space offset stored in `Cx.object_state`.
export AgentObjectState.Offset(&self): u32 {
    return self.offset_u32
}

/// Returns the trusted-space virtual address of this agent object-state record.
export AgentObjectState.Addr(&self): u64 {
    return self.rec.Addr()
}

/// Identity-hash PRNG seed word, in O(1).
export AgentObjectState.HashSeed(&self): u64 {
    return self.rec.Load(OffStatePrngS0)
}

/// Stores identity-hash PRNG seed word.
export AgentObjectState.SetHashSeed(&self, seed: u64) {
    _ = self.rec.Store(OffStatePrngS0, seed)
}

/// Identity-hash PRNG counter word, in O(1): one draw reads and writes it.
export AgentObjectState.HashCounter(&self): u64 {
    return self.rec.Load(OffStatePrngS1)
}

/// Stores identity-hash PRNG counter word.
export AgentObjectState.SetHashCounter(&self, counter: u64) {
    _ = self.rec.Store(OffStatePrngS1, counter)
}

/// Returns the trusted-space address of the per-agent root-shape table.
export AgentObjectState.RootShapeTableAddr(&self): u64 {
    return self.rec.Load(OffStateRootShapeTable)
}

/// Stores the trusted-space address of the per-agent root-shape table.
export AgentObjectState.SetRootShapeTableAddr(&self, addr: u64): bool {
    return self.rec.Store(OffStateRootShapeTable, addr)
}

/// Returns the trusted-space address of the per-agent shape transition overlay.
export AgentObjectState.TransitionOverlayAddr(&self): u64 {
    return self.rec.Load(OffStateTransitionOverlay)
}

/// Stores the trusted-space address of the per-agent shape transition overlay.
export AgentObjectState.SetTransitionOverlayAddr(&self, addr: u64): bool {
    return self.rec.Store(OffStateTransitionOverlay, addr)
}

/// Writes entry `slot` (0..63) of the per-agent string cursor cache.
export AgentObjectState.SetCursorCache(&self, slot: u32, str_key: u64, packed_cursor: u64): bool {
    if slot >= CursorCacheEntries {
        return false
    }
    base_off := OffStateCursorCache +% (u64(slot) *% 16)
    ok0 := self.rec.Store(base_off, str_key)
    ok1 := self.rec.Store(base_off +% 8, packed_cursor)
    return ok0 && ok1
}

/// Reads entry `slot` (0..63) of the T13 per-agent string cursor cache.
export AgentObjectState.GetCursorCache(&self, slot: u32): (ok: bool, str_key: u64, packed_cursor: u64) {
    if slot >= CursorCacheEntries {
        return (ok: false, str_key: 0, packed_cursor: 0)
    }
    base_off := OffStateCursorCache +% (u64(slot) *% 16)
    k := self.rec.Load(base_off)
    v := self.rec.Load(base_off +% 8)
    return (ok: true, str_key: k, packed_cursor: v)
}

/// Clears all 64 T13 string cursor cache entries (e.g., before GC invalidation if keyed by moving indices).
export AgentObjectState.ClearCursorCache(&self) {
    var i: u32 = 0
    for i < CursorCacheEntries {
        _ = self.SetCursorCache(i, 0, 0)
        i = i +% 1
    }
}

/// Writes entry `slot` (0..255) of the per-agent number-key cache: `str_word`
/// packs the atom's cage index and hash as `OffStateNumKeyCache` says.
export AgentObjectState.SetNumKeyCache(&self, slot: u32, num_bits: u64, str_word: u64): bool {
    if slot >= NumKeyCacheEntries {
        return false
    }
    base_off := OffStateNumKeyCache +% (u64(slot) *% 16)
    ok0 := self.rec.Store(base_off, num_bits)
    ok1 := self.rec.Store(base_off +% 8, str_word)
    return ok0 && ok1
}

/// Reads entry `slot` (0..255) of the PR1 per-agent number-key cache.
export AgentObjectState.GetNumKeyCache(&self, slot: u32): (ok: bool, num_bits: u64, str_word: u64) {
    if slot >= NumKeyCacheEntries {
        return (ok: false, num_bits: 0, str_word: 0)
    }
    base_off := OffStateNumKeyCache +% (u64(slot) *% 16)
    nb := self.rec.Load(base_off)
    sw := self.rec.Load(base_off +% 8)
    return (ok: true, num_bits: nb, str_word: sw)
}

/// Clears all 256 PR1 number-key cache entries.
export AgentObjectState.ClearNumKeyCache(&self) {
    var i: u32 = 0
    for i < NumKeyCacheEntries {
        _ = self.SetNumKeyCache(i, 0, 0)
        i = i +% 1
    }
}

/// The cached String word of the small integer `v`, or 0 when it is not cached yet or `v` is past
/// `SmallIntStringEntries`.
export AgentObjectState.SmallIntString(&self, v: u32): u64 {
    if v >= SmallIntStringEntries {
        return 0
    }
    return self.rec.Load(OffStateSmallIntStrings +% u64(v) *% SmallIntStringEntryBytes)
}

/// Caches `str_word`, the String word of ToString(`v`), for the small integer `v`; false past `SmallIntStringEntries`.
/// The word must name a cell that never moves and is never freed while the agent lives (an atom, T14).
export AgentObjectState.SetSmallIntString(&self, v: u32, str_word: u64): bool {
    if v >= SmallIntStringEntries {
        return false
    }
    return self.rec.Store(OffStateSmallIntStrings +% u64(v) *% SmallIntStringEntryBytes, str_word)
}

/// Releases the trusted-space agent object-state allocation and clears `agent_cx.object_state`.
export AgentObjectState.Release(self, agent_cx: mut cx.Cx) {
    AgentObjectState(alloc, rec, offset_u32) := self
    _ = offset_u32
    agent_cx.object_state = 0
    _ = alloc.FreeRecord(rec)
}
