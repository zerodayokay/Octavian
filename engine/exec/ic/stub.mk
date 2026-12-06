// Why: inline-cache templates in Glint and the op-list interpreter need one cache-line-sized, fixed-offset record describing every IC stub.
// What: StubRecord, stub-kind constants (StubKindGet..StubKindGlobal), reserved indices (GenericStub, MegamorphicStub, FirstStub), limits (MaxStubOps, MaxStubParams), layout offsets, and IsStubIndex / StubRecord.Param.
// How: packs next link, template index, op-pool offset, case id, kind, counts, chain length, and up to 5 u64 params into one 64-byte struct while keeping variable-length op lists in StubTable's op pool.

import std.mem

// Stub kinds. Each kind has its own record table, so a masked index from a site
// always names a stub of the site's kind.

/// A property read's stub.
export const StubKindGet: u8 = 0
/// A property write's stub.
export const StubKindSet: u8 = 1
/// A property definition's stub.
export const StubKindDefine: u8 = 2
/// An `in` test's stub.
export const StubKindHas: u8 = 3
/// A `delete`'s stub.
export const StubKindDelete: u8 = 4
/// A call's stub (known callee).
export const StubKindCall: u8 = 5
/// An iteration's stub.
export const StubKindIterate: u8 = 6
/// A global variable access's stub.
export const StubKindGlobal: u8 = 7
/// The number of stub kinds, so of side tables per cluster.
export const StubKindCount: int = 8

/// Record index 0 of every table: the chain's end, the generic record. An empty site's head names it.
export const GenericStub: u32 = 0
/// Record index 1 of every table: the megamorphic record, whose template probes the shape's own tables.
export const MegamorphicStub: u32 = 1
/// The first record index a stub can take; every index below it is a reserved record of its table.
export const FirstStub: u32 = 2

/// The case id of the generic record. Case ids stay below `CaseMegamorphic`.
export const CaseGeneric: u16 = 0xFFFF
/// The case id of the megamorphic record.
export const CaseMegamorphic: u16 = 0xFFFE

/// The template index of a record no template has been compiled for yet.
// OCT: placeholder until the IC template compiler installs a compiled or interpreter template index.
export const UncompiledTemplate: u32 = 0

/// A stub's op list is at most 32 ops.
export const MaxStubOps: int = 32
/// The params a record holds (up to 5, covering getter and setter cases).
export const MaxStubParams: int = 5

/// One stub record, 64 bytes: one cache line holds everything a hit reads. Immutable once published.
export struct StubRecord {
    /// The next record of the chain; `GenericStub` ends a chain.
    export next: u32
    /// The code-table index of the record's machine template, `UncompiledTemplate` until compiled.
    export template: u32
    /// The byte offset of the op list in the table's op pool.
    export ops: u32
    /// The IC case that attached the stub; Ray's arm is selected by it.
    export case_id: u16
    /// The stub kind, the same for every record of one table.
    export kind: u8
    /// The op list's op count, at most `MaxStubOps`.
    export op_count: u8
    /// The params' count, at most `MaxStubParams`.
    export param_count: u8
    /// The number of records from this one to the chain's end, this one included (saturating at 255), so an append
    /// checks the chain limit with one record read instead of a walk.
    export chain_len: u8
    /// Inline stub parameters: shape ids, slot offsets, hop counts, validity-cell numbers, atoms, elements kinds,
    /// and code-table indexes; never a cage reference.
    export params: [MaxStubParams]u64
}

/// The record's size, which a template scales a record index by.
export const StubRecordSize: int = SizeOf[StubRecord]()
/// Byte offset of `StubRecord.next` (0).
export const OffStubNext: int = mem.OffsetOf[StubRecord]("next")
/// Byte offset of `StubRecord.template` (4).
export const OffStubTemplate: int = mem.OffsetOf[StubRecord]("template")
/// Byte offset of `StubRecord.ops` (8).
export const OffStubOps: int = mem.OffsetOf[StubRecord]("ops")
/// Byte offset of `StubRecord.case_id` (12).
export const OffStubCaseId: int = mem.OffsetOf[StubRecord]("case_id")
/// Byte offset of `StubRecord.kind` (14).
export const OffStubKind: int = mem.OffsetOf[StubRecord]("kind")
/// Byte offset of `StubRecord.op_count` (15).
export const OffStubOpCount: int = mem.OffsetOf[StubRecord]("op_count")
/// Byte offset of `StubRecord.param_count` (16).
export const OffStubParamCount: int = mem.OffsetOf[StubRecord]("param_count")
/// Byte offset of `StubRecord.chain_len` (17).
export const OffStubChainLen: int = mem.OffsetOf[StubRecord]("chain_len")
/// Byte offset of `StubRecord.params` (24): param i is at 24 + 8 i, `[r10 + 24 + 8 i]` in a template.
export const OffStubParams: int = mem.OffsetOf[StubRecord]("params")

/// A reserved record of `kind`: the generic end of every chain, or the megamorphic record.
ReservedRecord(kind: u8, case_id: u16): StubRecord {
    return StubRecord(
        next: GenericStub,
        template: UncompiledTemplate,
        ops: 0,
        case_id: case_id,
        kind: kind,
        op_count: 0,
        param_count: 0,
        chain_len: 0,
        params: [0; MaxStubParams],
    )
}

/// True iff `index` names a stub rather than one of its table's reserved records.
export IsStubIndex(index: u32): bool {
    return index >= FirstStub
}

/// Param `i` of the record, 0 past `param_count` (an index from a corrupted op list reads 0, never another field).
export StubRecord.Param(&self, i: u8): u64 {
    if i >= self.param_count || int(i) >= MaxStubParams {
        return 0
    }
    return self.params[int(i)]
}
