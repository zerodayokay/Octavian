// Why: Exports byte offsets of `realm.RealmRecord` fields addressed through `cx.realm` in generated code.
// What: `RealmDepsBase`, `RealmIndex`, `RealmPrimary`, `RealmSubspaceBase`, `RealmSubspaceMask`, `RealmCellsBase`, `RealmCellsMask`, `RealmGlobalDict`, `RealmScriptScope`, `RealmProtoVersion`, `RealmIntrinsics`, and `RealmIntrinsicBytes`.
// How: Uses `mem.OffsetOf` over `oct_object.realm.RealmRecord`, keeping header fields within the `disp8` range while placing the intrinsics array at offset 128.

import oct_heap.word
import oct_object.realm
import std.mem

/// The dependency table's base address: the byte of code object i is at that base + i.
export const RealmDepsBase: int = mem.OffsetOf[realm.RealmRecord]("deps_base")

/// The realm's number in its agent (low 32 bits), the word `SameRealm` compares.
export const RealmIndex: int = mem.OffsetOf[realm.RealmRecord]("index")

/// The record address of the agent's primary realm, where a public shape's intrinsic prototype resolves.
export const RealmPrimary: int = mem.OffsetOf[realm.RealmRecord]("primary")

/// The subspace table's base: one record address per subspace, 0 for none.
export const RealmSubspaceBase: int = mem.OffsetOf[realm.RealmRecord]("subspace_base")

/// The mask a subspace number takes before it indexes the subspace table.
export const RealmSubspaceMask: int = mem.OffsetOf[realm.RealmRecord]("subspace_mask")

/// The validity cells' state words' base, u32 each.
export const RealmCellsBase: int = mem.OffsetOf[realm.RealmRecord]("cells_base")

/// The mask a cell number takes before it indexes the state words.
export const RealmCellsMask: int = mem.OffsetOf[realm.RealmRecord]("cells_mask")

/// The global dictionary cells' base, or 0 if unset.
export const RealmGlobalDict: int = mem.OffsetOf[realm.RealmRecord]("dict_base")

/// The script scope cells' base: 0, likewise.
export const RealmScriptScope: int = mem.OffsetOf[realm.RealmRecord]("scope_base")

/// Version invalidating cached prototype transitions in the current realm.
export const RealmProtoVersion: int = mem.OffsetOf[realm.RealmRecord]("proto_version")

/// The realm's intrinsic table: intrinsic n's value word is at RealmIntrinsics + RealmIntrinsicBytes * n.
export const RealmIntrinsics: int = mem.OffsetOf[realm.RealmRecord]("intrinsics")

/// Bytes of one intrinsic slot, a value word.
export const RealmIntrinsicBytes: int = SizeOf[word.Value]()
