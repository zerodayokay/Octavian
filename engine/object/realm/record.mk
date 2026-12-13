// Why: JIT and baseline compiled code need a fixed-address trusted-space header per realm for fast loads of dependency bytes, intrinsics, and global cells.
// What: RealmRecord, RecordWords, offset/word constants, NewRecord, NewRecordWithGlobals, and IntrinsicWord.
// How: allocates a single pinned 4 KiB TrustedTable[u64] per realm whose base address sits in cx.realm from Realm.New until Realm.Release.

import oct_heap.word
import oct_platform.vm

// The trusted-space realm record. A
// Realm owns one: a `vm.TrustedTable[u64]` of `RecordWords` words in its own reservation, outside both cages, its
// base fixed from `Realm.New` to `Realm.Release`. `cx.realm` holds that base (`oct_exec.runtime.EnterRealm`), so
// generated code reaches the realm's dependency bytes, intrinsics and validity cells from `r15` with two loads, and
// the realm's Mk methods read and write the same words: the record is the one home of the intrinsic table, which the
// collector scans and rewrites through `GetIntrinsic` and `RewriteIntrinsic`.

/// The record's layout, word by word: it names the offsets `oct_jit.layout` pins (`mem.OffsetOf`) and is never
/// instantiated; the words live in `Realm.rec`, written only by `Realm`'s methods. Every address word is a
/// trusted-space address, so the record is never copied into a cage (C15). The reserved words 80 to 127 are zero and
/// keep room for one-load JIT variants and the global object's value word.
export struct RealmRecord {
    /// 0: the base of the realm's dependency bytes (`DepTable.BaseAddr`): the byte of code object i is at base + i
    /// Fixed for the realm's life: the table commits in place.
    export deps_base: u64
    /// 8: the realm's number in its agent, in the low 32 bits: the word `SameRealm` compares.
    export index: u64
    /// 16: the record address of the realm of subspace 0, the agent's primary realm (A-23, CT12.1): its own address in a
    /// primary realm, 0 in a secondary one until it is linked to the primary.
    export primary: u64
    /// 24: the base of the subspace table, one record address per subspace, 0 for none (S4, VC2).
    export subspace_base: u64
    /// 32: the subspace table's committed length minus one, the mask a subspace number takes (SX8).
    export subspace_mask: u64
    /// 40: the base of the realm's validity-cell state words, u32 each (`AssumptionTable.StatesBase`; VC1, VC5).
    export cells_base: u64
    /// 48: the state words' committed length minus one, republished after every growth (VC1's mask).
    export cells_mask: u64
    /// 56: the base of the global dictionary's cells (`GlobalObject.DictBaseAddr`).
    export dict_base: u64
    /// 64: the base of the script scope's cells (`GlobalObject.ScopeBaseAddr`).
    export scope_base: u64
    /// 72: monotonic version of the prototype chain, shared by Ray and Glint.
    export proto_version: u64
    /// 80 to 127: zero.
    export reserved: [6]u64
    /// 128: intrinsic n's value word at 128 + 8n, for every u8 intrinsic number (CT12.1); `undefined` until installed.
    export intrinsics: [256]u64
}

/// The record's words: one committed 4 KiB page, a power of two that covers `RealmRecord`.
export const RecordWords: u32 = 512

/// Word numbers of the header (byte offset / 8, as `RealmRecord` lays them out; the record test checks each).
const WordDepsBase: u32 = 0
const WordIndex: u32 = 1
const WordPrimary: u32 = 2
const WordSubspaceBase: u32 = 3
const WordSubspaceMask: u32 = 4
const WordCellsBase: u32 = 5
const WordCellsMask: u32 = 6
const WordDictBase: u32 = 7
const WordScopeBase: u32 = 8
const WordProtoVersion: u32 = 9
/// Word of intrinsic 0.
const WordIntrinsic0: u32 = 16

/// The most subspaces a realm routes: the 16-bit field's every value.
const SubspaceMax: u32 = 1 << 16

/// The subspace table's first commit: one page of record addresses.
const SubspaceInit: u32 = 512

/// Makes a record for realm `index` whose dependency bytes start at `deps_base` and whose state words start at
/// `cells_base` with `cells_len` committed: header words set, every intrinsic `undefined`, every other word zero.
NewRecord(index: u32, deps_base: u64, cells_base: u64, cells_len: u32): vm.Error!vm.TrustedTable[u64] {
    return try NewRecordWithGlobals(index, deps_base, cells_base, cells_len, 0, 0)
}

/// Makes a record for realm `index` populating `dict_base` (offset 56) and `scope_base` (offset 64).
NewRecordWithGlobals(index: u32, deps_base: u64, cells_base: u64, cells_len: u32, dict_base: u64, scope_base: u64): vm.Error!vm.TrustedTable[u64] {
    rec := try vm.TrustedTable[u64].New(RecordWords, RecordWords, 0)
    _ = rec.Set(WordDepsBase, deps_base)
    _ = rec.Set(WordIndex, u64(index))
    _ = rec.Set(WordCellsBase, cells_base)
    _ = rec.Set(WordCellsMask, u64(cells_len -% 1))
    _ = rec.Set(WordDictBase, dict_base)
    _ = rec.Set(WordScopeBase, scope_base)
    _ = rec.Set(WordProtoVersion, 1)
    for w in WordIntrinsic0..IntrinsicWord(256) {
        _ = rec.Set(w, word.Undefined)
    }
    return rec
}

/// The record word of intrinsic number `i` (below 256, so inside the record).
IntrinsicWord(i: u32): u32 {
    return WordIntrinsic0 +% i
}
