// Why: Spectrum lowering needs read-only access to operation case tables and live realm/IC feedback through an abstract source interface.
// What: LowRows, LowNoIcKind, LowRowsFor, LowRowsOf, LowHostFast, LowShapeKind, LowGlobalInfo, LowBrandAccessor, LowJsFast, LowDataBufferInfo, LowAtomicsInfo, LowSource, LowStubSource, and LowGenericRecord.
// How: Maps each non-stub Spectrum opcode to generated SemData rows and provides typed feedback structs and a LowSource trait implemented by both live compiler adapters and test stubs.

import helios_gen
import oct_exec.ic
import oct_front.lumen
import oct_front.spectrum.defs.builtins
import oct_front.spectrum.ops
import oct_front.spectrum.sem
import oct_heap.word
import oct_object.protector

/// One operation's rows: its Lumen row, its cases in definition order (`sem.CaseRec`, IC cases flagged), and every
/// case's steps in record order, each naming its case (`sem.Step`), the steps of one case contiguous. Value ids are
/// below `nvals`.
export plain view struct LowRows {
    /// The operation.
    export op: ops.Op
    /// Its Lumen row: the operands the steps' operand values name, the destination register, the slot.
    export meta: sem.OperandRow
    /// The cases, in definition order; an IC case's index is its case id.
    export cases: []sem.CaseRec
    /// The steps of every case.
    export steps: []sem.Step
    /// One past the largest value id a step defines or reads.
    export nvals: int
    /// The stub kind of its IC cases (`ic.StubKindGet`...), or `LowNoIcKind` when it has none.
    export ic_kind: u8
}

/// `LowRows.ic_kind` of an operation with no IC case.
export const LowNoIcKind: u8 = 0xFF

/// The rows of operation `op` (`SemData` and `Effects` rows for all 58 non-stub Spectrum ops), or none: the generic call.
export LowRowsFor(op: ops.Op): ?LowRows {
    return match op {
        // Group 1: Arithmetic, bitwise, unary, conversions (25 ops)
        .Add { some(LowRowsFrom(op, helios_gen.AddCases, helios_gen.AddSteps, helios_gen.AddValueCount, LowNoIcKind)) }
        .Sub { some(LowRowsFrom(op, helios_gen.SubCases, helios_gen.SubSteps, helios_gen.SubValueCount, LowNoIcKind)) }
        .Mul { some(LowRowsFrom(op, helios_gen.MulCases, helios_gen.MulSteps, helios_gen.MulValueCount, LowNoIcKind)) }
        .Div { some(LowRowsFrom(op, helios_gen.DivCases, helios_gen.DivSteps, helios_gen.DivValueCount, LowNoIcKind)) }
        .Mod { some(LowRowsFrom(op, helios_gen.ModCases, helios_gen.ModSteps, helios_gen.ModValueCount, LowNoIcKind)) }
        .Exp { some(LowRowsFrom(op, helios_gen.ExpCases, helios_gen.ExpSteps, helios_gen.ExpValueCount, LowNoIcKind)) }
        .BitAnd { some(LowRowsFrom(op, helios_gen.BitAndCases, helios_gen.BitAndSteps, helios_gen.BitAndValueCount, LowNoIcKind)) }
        .BitOr { some(LowRowsFrom(op, helios_gen.BitOrCases, helios_gen.BitOrSteps, helios_gen.BitOrValueCount, LowNoIcKind)) }
        .BitXor { some(LowRowsFrom(op, helios_gen.BitXorCases, helios_gen.BitXorSteps, helios_gen.BitXorValueCount, LowNoIcKind)) }
        .Shl { some(LowRowsFrom(op, helios_gen.ShlCases, helios_gen.ShlSteps, helios_gen.ShlValueCount, LowNoIcKind)) }
        .Sar { some(LowRowsFrom(op, helios_gen.SarCases, helios_gen.SarSteps, helios_gen.SarValueCount, LowNoIcKind)) }
        .Shr { some(LowRowsFrom(op, helios_gen.ShrCases, helios_gen.ShrSteps, helios_gen.ShrValueCount, LowNoIcKind)) }
        .Neg { some(LowRowsFrom(op, helios_gen.NegCases, helios_gen.NegSteps, helios_gen.NegValueCount, LowNoIcKind)) }
        .BitNot { some(LowRowsFrom(op, helios_gen.BitNotCases, helios_gen.BitNotSteps, helios_gen.BitNotValueCount, LowNoIcKind)) }
        .Inc { some(LowRowsFrom(op, helios_gen.IncCases, helios_gen.IncSteps, helios_gen.IncValueCount, LowNoIcKind)) }
        .Dec { some(LowRowsFrom(op, helios_gen.DecCases, helios_gen.DecSteps, helios_gen.DecValueCount, LowNoIcKind)) }
        .ToNumber { some(LowRowsFrom(op, helios_gen.ToNumberCases, helios_gen.ToNumberSteps, helios_gen.ToNumberValueCount, LowNoIcKind)) }
        .ToNumeric { some(LowRowsFrom(op, helios_gen.ToNumericCases, helios_gen.ToNumericSteps, helios_gen.ToNumericValueCount, LowNoIcKind)) }
        .ToString { some(LowRowsFrom(op, helios_gen.ToStringCases, helios_gen.ToStringSteps, helios_gen.ToStringValueCount, LowNoIcKind)) }
        .ToPropertyKey { some(LowRowsFrom(op, helios_gen.ToPropertyKeyCases, helios_gen.ToPropertyKeySteps, helios_gen.ToPropertyKeyValueCount, LowNoIcKind)) }
        .Not { some(LowRowsFrom(op, helios_gen.NotCases, helios_gen.NotSteps, helios_gen.NotValueCount, LowNoIcKind)) }
        .TypeOf { some(LowRowsFrom(op, helios_gen.TypeOfCases, helios_gen.TypeOfSteps, helios_gen.TypeOfValueCount, LowNoIcKind)) }
        .AddImm { some(LowRowsFrom(op, helios_gen.AddImmCases, helios_gen.AddImmSteps, helios_gen.AddImmValueCount, LowNoIcKind)) }
        .SubImm { some(LowRowsFrom(op, helios_gen.SubImmCases, helios_gen.SubImmSteps, helios_gen.SubImmValueCount, LowNoIcKind)) }
        .ToObject { some(LowRowsFrom(op, helios_gen.ToObjectCases, helios_gen.ToObjectSteps, helios_gen.ToObjectValueCount, LowNoIcKind)) }
        // Group 2: Comparisons and predicates (10 ops)
        .Eq { some(LowRowsFrom(op, helios_gen.EqCases, helios_gen.EqSteps, helios_gen.EqValueCount, LowNoIcKind)) }
        .StrictEq { some(LowRowsFrom(op, helios_gen.StrictEqCases, helios_gen.StrictEqSteps, helios_gen.StrictEqValueCount, LowNoIcKind)) }
        .Ne { some(LowRowsFrom(op, helios_gen.NeCases, helios_gen.NeSteps, helios_gen.NeValueCount, LowNoIcKind)) }
        .StrictNe { some(LowRowsFrom(op, helios_gen.StrictNeCases, helios_gen.StrictNeSteps, helios_gen.StrictNeValueCount, LowNoIcKind)) }
        .Lt { some(LowRowsFrom(op, helios_gen.LtCases, helios_gen.LtSteps, helios_gen.LtValueCount, LowNoIcKind)) }
        .Le { some(LowRowsFrom(op, helios_gen.LeCases, helios_gen.LeSteps, helios_gen.LeValueCount, LowNoIcKind)) }
        .Gt { some(LowRowsFrom(op, helios_gen.GtCases, helios_gen.GtSteps, helios_gen.GtValueCount, LowNoIcKind)) }
        .Ge { some(LowRowsFrom(op, helios_gen.GeCases, helios_gen.GeSteps, helios_gen.GeValueCount, LowNoIcKind)) }
        .IsUndefOrNull { some(LowRowsFrom(op, helios_gen.IsUndefOrNullCases, helios_gen.IsUndefOrNullSteps, helios_gen.IsUndefOrNullValueCount, LowNoIcKind)) }
        .IsUndef { some(LowRowsFrom(op, helios_gen.IsUndefCases, helios_gen.IsUndefSteps, helios_gen.IsUndefValueCount, LowNoIcKind)) }
        // Group 3: Property & keyed IC ops (6 ops)
        .GetNamed { some(LowRowsFrom(op, helios_gen.GetNamedCases, helios_gen.GetNamedSteps, helios_gen.GetNamedValueCount, ic.StubKindGet)) }
        .SetNamed { some(LowRowsFrom(op, helios_gen.SetNamedCases, helios_gen.SetNamedSteps, helios_gen.SetNamedValueCount, ic.StubKindSet)) }
        .GetKeyed { some(LowRowsFrom(op, helios_gen.GetKeyedCases, helios_gen.GetKeyedSteps, helios_gen.GetKeyedValueCount, ic.StubKindGet)) }
        .SetKeyed { some(LowRowsFrom(op, helios_gen.SetKeyedCases, helios_gen.SetKeyedSteps, helios_gen.SetKeyedValueCount, ic.StubKindSet)) }
        .HasKeyed { some(LowRowsFrom(op, helios_gen.HasKeyedCases, helios_gen.HasKeyedSteps, helios_gen.HasKeyedValueCount, ic.StubKindHas)) }
        .GetNamedOpt { some(LowRowsFrom(op, helios_gen.GetNamedOptCases, helios_gen.GetNamedOptSteps, helios_gen.GetNamedOptValueCount, ic.StubKindGet)) }
        // Group 4: Moves, constants, control (16 ops)
        .Jmp { some(LowRowsFrom(op, helios_gen.JmpCases, helios_gen.JmpSteps, helios_gen.JmpValueCount, LowNoIcKind)) }
        .JmpTrue { some(LowRowsFrom(op, helios_gen.JmpTrueCases, helios_gen.JmpTrueSteps, helios_gen.JmpTrueValueCount, LowNoIcKind)) }
        .JmpFalse { some(LowRowsFrom(op, helios_gen.JmpFalseCases, helios_gen.JmpFalseSteps, helios_gen.JmpFalseValueCount, LowNoIcKind)) }
        .JmpNullish { some(LowRowsFrom(op, helios_gen.JmpNullishCases, helios_gen.JmpNullishSteps, helios_gen.JmpNullishValueCount, LowNoIcKind)) }
        .JmpUndef { some(LowRowsFrom(op, helios_gen.JmpUndefCases, helios_gen.JmpUndefSteps, helios_gen.JmpUndefValueCount, LowNoIcKind)) }
        .Return { some(LowRowsFrom(op, helios_gen.ReturnCases, helios_gen.ReturnSteps, helios_gen.ReturnValueCount, LowNoIcKind)) }
        .Throw { some(LowRowsFrom(op, helios_gen.ThrowCases, helios_gen.ThrowSteps, helios_gen.ThrowValueCount, LowNoIcKind)) }
        .LdConst { some(LowRowsFrom(op, helios_gen.LdConstCases, helios_gen.LdConstSteps, helios_gen.LdConstValueCount, LowNoIcKind)) }
        .Mov { some(LowRowsFrom(op, helios_gen.MovCases, helios_gen.MovSteps, helios_gen.MovValueCount, LowNoIcKind)) }
        .LdUndef { some(LowRowsFrom(op, helios_gen.LdUndefCases, helios_gen.LdUndefSteps, helios_gen.LdUndefValueCount, LowNoIcKind)) }
        .LdNull { some(LowRowsFrom(op, helios_gen.LdNullCases, helios_gen.LdNullSteps, helios_gen.LdNullValueCount, LowNoIcKind)) }
        .LdTrue { some(LowRowsFrom(op, helios_gen.LdTrueCases, helios_gen.LdTrueSteps, helios_gen.LdTrueValueCount, LowNoIcKind)) }
        .LdFalse { some(LowRowsFrom(op, helios_gen.LdFalseCases, helios_gen.LdFalseSteps, helios_gen.LdFalseValueCount, LowNoIcKind)) }
        .LdInt { some(LowRowsFrom(op, helios_gen.LdIntCases, helios_gen.LdIntSteps, helios_gen.LdIntValueCount, LowNoIcKind)) }
        .Loop { some(LowRowsFrom(op, helios_gen.LoopCases, helios_gen.LoopSteps, helios_gen.LoopValueCount, LowNoIcKind)) }
        .ReThrow { some(LowRowsFrom(op, helios_gen.ReThrowCases, helios_gen.ReThrowSteps, helios_gen.ReThrowValueCount, LowNoIcKind)) }
        // Group 5: Call (1 op)
        .LdCallee { some(LowRowsFrom(op, helios_gen.LdCalleeCases, helios_gen.LdCalleeSteps, helios_gen.LdCalleeValueCount, LowNoIcKind)) }
        _ { none }
    }
}

/// The rows of the definition `s` recorded for `op`, its IC cases of stub kind `ic_kind`. O(steps).
export LowRowsOf(op: ops.Op, s: &sem.Sem, ic_kind: u8): LowRows from s {
    steps := s.Steps()
    var top := 0
    for st in steps {
        top = LowMaxId(top, st.result.id)
        for i in 0..int(st.arg_count) {
            top = LowMaxId(top, st.args[i].id)
        }
    }
    return LowRowsFrom(op, s.Cases(), steps, top + 1, ic_kind)
}

LowRowsFrom(op: ops.Op, cases: []sem.CaseRec, steps: []sem.Step, nvals: int, ic_kind: u8): LowRows from cases, steps {
    return LowRows(op: op, meta: ops.OpMetaOf(op), cases: cases, steps: steps, nvals: nvals, ic_kind: ic_kind)
}

// The larger of `top` and value id `id`.
LowMaxId(top: int, id: u16): int {
    return if int(id) > top { int(id) } else { top }
}

/// 4-bit per-argument guard nibble in `LowHostFast.arg_guards`: no tag guard required (`JsValue` / `bool`).
export const LowHostArgAny: u8 = 0
/// 4-bit per-argument guard nibble in `LowHostFast.arg_guards`: requires `CheckTag(Number)` before `CallFast`.
export const LowHostArgNumber: u8 = 1
/// 4-bit per-argument guard nibble in `LowHostFast.arg_guards`: requires `CheckTag(String)` before `CallFast`.
export const LowHostArgString: u8 = 2
/// Bit width of each per-argument guard nibble in `LowHostFast.arg_guards`.
export const LowHostArgGuardBits: u64 = 4
/// Bitmask for one 4-bit per-argument guard nibble in `LowHostFast.arg_guards`.
export const LowHostArgGuardMask: u64 = 0xF
/// Maximum number of arguments encoded in `LowHostFast.arg_guards` (16 nibbles in `u64`).
export const LowHostMaxGuardedArgs: u32 = 16
/// High-bit tag in `CallFast` host-fast entry id marking direct `Op.CreateClosure` promotion.
/// Low 29 bits (`LowHostCreateClosureFnMask`) hold the verified child `fn_index`.
export const LowHostCreateClosureBit: u32 = 0x2000_0000
/// Bitmask extracting the verified child `fn_index` from a `LowHostCreateClosureBit` host-fast entry id.
export const LowHostCreateClosureFnMask: u32 = 0x1FFF_FFFF
/// Flag bit in `LoadTypedArray`/`StoreTypedArray` immediate indicating an unshared object-cage `ArrayBuffer`.
/// When set, bits `0..7` carry `elements.KindTyped*`, bit `8` is `TypedKindObjCageBit`, and bits `16..45` carry `byteOffset`.
export const TypedKindObjCageBit: u64 = 1 << 8
/// Mask extracting the raw `elements.KindTyped*` value from a `LoadTypedArray`/`StoreTypedArray` immediate.
export const TypedKindRawMask: u64 = 0xFF
/// Bit shift packing the guarded TypedArray `byteOffset` into an unshared `LoadTypedArray`/`StoreTypedArray` immediate.
export const TypedKindOffsetShift: u64 = 16
/// Maximum guarded TypedArray `byteOffset` encodable in `TypedKindObjCageBit` signed x64 displacement (`<= 1 GiB - 1`).
export const TypedMaxUnsharedByteOffset: u64 = 0x3FFF_FFFF

/// A host function's `fast_ok` descriptor as the lowering reads it (06 B1, B3): the index of its fast entry in
/// the cluster's host-function table, its arity, the call flags its descriptor declares (`helios_ir.CallMay*`: may
/// throw (`Throw!T`, B4); a `fast_ok` function may neither collect nor run script), whether the entry's parameters and
/// result are value words, and optional packed 4-bit per-argument tag guard nibbles (`LowHostArg*`).
export struct LowHostFast {
    /// The fast entry's index in the host-function table.
    export entry: u32
    /// The arguments the fast entry takes (after `this`).
    export arity: u8
    /// The descriptor's flags, as call flags.
    export flags: u8
    /// True when every parameter and the result are `octavian.Value` (value words, passed as they are); false when one is
    /// a scalar the entry takes unboxed or a `Ref[T]` it takes as a brand-guarded raw index.
    export values: bool
    /// Packed 4-bit per-argument guard nibbles (`LowHostArg*`) for JS args `0..min(arity, 16) - 1`.
    export arg_guards: u64
}

/// Coarse shape classification read from `ShapeSpace` during Helios lowering (`O12A`).
export enum LowShapeKind: u8 {
    /// Invalid or unknown shape id.
    Unknown
    /// Ordinary JS object or array shape (non-exotic).
    Ordinary
    /// Exotic-get shape (`ShapeFlagExoticGet`, PR4: WindowProxy, Location, module namespace).
    Exotic
    /// Immutable cluster-shared `SharedStruct` shape (`EX10`, `A12`/`A13`).
    SharedStruct
    /// Immutable cluster-shared `SharedArray` shape (`EX10`, `A13`).
    SharedArray
    /// Integer-indexed exotic TypedArray shape (`EX6`, `TA1`).
    TypedArray
    /// Ordinary JS closure / function shape (`CL1`).
    Function
    /// Ordinary JS Array exotic shape (`EX1`, `E10`: `internal_words == 1`, `OffArrayLength == 16`).
    Array
}

/// Live EX8 / VC7 global property cell descriptor read during Helios lowering.
export struct LowGlobalInfo {
    /// Trusted `GlobalCellTable` slot index.
    export slot: u32
    /// True when the binding lives in `script_scope` (top-level lexical), false for `global_dict`.
    export is_scope: bool
    /// Current VC7 specialization state.
    export state: protector.GlobalCellState
    /// True when writable (`shape.AttrWritable`).
    export writable: bool
    /// True when non-configurable (`(attrs & shape.AttrConfigurable) == 0`, so never deleted).
    export non_configurable: bool
    /// Guarding validity cell id, or `protector.InvalidCellId`.
    export validity_cell: u32
    /// Current value word (safe to fold only when `state == Constant` and J5 primitive).
    export const_val: word.Value
    /// Value kind for `Constant` / `ConstantType` cells.
    export value_kind: protector.GlobalValueKind
    /// Observed object shape id when `value_kind == Object`, else `0`.
    export shape_id: u32
}

/// Inline `BrandSlot` host accessor descriptor.
export struct LowBrandAccessor {
    /// Inclusive lower bound of the accepted native brand id range.
    export brand_lo: u32
    /// Inclusive upper bound of the accepted native brand id range.
    export brand_hi: u32
    /// Byte offset of the inline native member word inside the wrapper cell.
    export member_off: u32
    /// True for a setter (`StoreField`), false for a getter (`LoadField`).
    export is_store: bool
    /// Guarded receiver shape id proving no own property shadows the prototype accessor (`0` refused).
    export shape_id: u32
    /// Realm VC4 validity cell guarding the prototype accessor chain (`BuildNoCell` / `InvalidCellId` refused).
    export validity_cell: u32
}

/// Monomorphic JS fast-entry call descriptor for non-inlined callees.
export struct LowJsFast {
    /// Callee code-object index in the cluster's code table.
    export code_index: u32
    /// Declared parameter count (`argc == arity` required for fast entry).
    export arity: u16
}

/// Guarded `SharedArrayBuffer` data-cage backing-store descriptor for TypedArray accesses.
/// Proves the backing buffer is an `InstanceSharedArrayBuffer` pointing at `store_idx` whose immutable
/// data-cage base offset is `data_offset` (`SharedStoreView(store_idx).offset`).
export struct LowDataBufferInfo {
    /// Observed `InstanceSharedArrayBuffer` shape id (`0` when unshared/unknown -> stay generic).
    export buf_shape_id: u32
    /// Observed `trusted.StoreIndex.raw` stored in `buf.OffBufferMeta & 0xFFFF_FFFF`.
    export store_idx: u32
    /// Immutable data-cage byte offset (`SharedStoreView(store_idx).offset`) of the backing store.
    export data_offset: u64
}

/// Live `Atomics` call-site feedback.
export struct LowAtomicsInfo {
    /// The canonical `AtomicsOp` being invoked.
    export op: builtins.AtomicsOp
    /// Observed receiver shape id (TypedArray or `SharedStruct`).
    export shape_id: u32
    /// Observed elements kind (`KindTyped*` for TypedArray, `SharedStructAtomicKind` for `SharedStruct`).
    export elem_kind: u8
    /// Byte offset of the `SharedStruct` field (0 for TypedArrays).
    export field_off: u32
    /// Public string cage index of the guarded `SharedStruct` field key (`0` refused on `SharedStruct`).
    export key_public_index: u32
    /// Observed `InstanceSharedArrayBuffer` shape id for TypedArray `Atomics` (`0` refused).
    export buf_shape_id: u32
    /// Observed `SharedStore` index packed in `buf.OffBufferMeta & 0xFFFF_FFFF`.
    export store_idx: u32
    /// Immutable data-cage byte offset of the `SharedStore` (`SharedStoreView(store_idx).offset`).
    export data_offset: u64
    /// True for `SharedStruct` overload, false for TypedArray.
    export is_shared_struct: bool
    /// True when the result register is dead (`lock and/or/xor` elision hint).
    export result_unused: bool
}

/// Verified child closure capture metadata supplied to Helios `Op.CreateClosure` lowering.
export plain view struct LowClosureDesc {
    /// Verified child function index in the cluster's code table.
    export child_fn_index: u32
    /// Capture descriptors from the child's verified Lumen image (inline captures only, `<= MaxInlineCaptures`).
    export captures: []lumen.CaptureDesc
}

/// What a compile reads beside the code record and the feedback. `LowClusterSource` (`low_cluster.mk`) reads the live
/// cluster/agent tables (`StubTable`, `RayIcCache`, `ShapeSpace`, `GlobalCellTable`); tests fake it; `LowStubSource`
/// supplies generated rows without live cluster tables.
export interface LowSource {
    /// The rows of operation `op`, or none for the generic call.
    Rows(&self, op: ops.Op): ?LowRows
    /// The stub record `index` of stub kind `kind`'s table, masked to the table (CT7.4, CT7.7: immutable once
    /// published, read directly).
    Record(&self, kind: u8, index: u32): ic.StubRecord
    /// True when shape `shape` has the exotic-get flag (a WindowProxy, a Location, a module namespace...)
    /// or is a cluster-shared exotic (`SharedStruct`, `SharedArray`), so no plain shape check may stand for its stubs.
    Exotic(&self, shape: u32): bool
    /// The `fast_ok` descriptor of the host function call feedback names by `target`, or none.
    HostFast(&self, target: u32): ?LowHostFast
    /// The function index of the cluster's native 0 (`runtime.NativeTable.Index(0)`), from which the builtin call
    /// intrinsics know their builtins, or `LowNoOrdinal` when no native table is connected (they stay
    /// off).
    NativeBase(&self): u32
    /// The descriptor of host fast entry `entry`, or none.
    HostEntry(&self, entry: u32): ?LowHostFast
    /// Live Ray `PropIcSite` feedback for `(fn_index, pc, key_atom)` in the compiling realm, or none.
    RayPropSite(&self, fn_index: u32, pc: u32, key_atom: u32): ?ic.PropIcSite
    /// Live Ray `KeyedIcSite` feedback for `(fn_index, pc)`, or none.
    RayKeyedSite(&self, fn_index: u32, pc: u32): ?ic.KeyedIcSite
    /// A one-item packed push seen by the current agent, if available.
    PackedPushSite(&self): ?ic.PackedPush
    /// Live EX8/VC7 global cell state for `(fn_index, pc, key_atom)`, or none.
    GlobalInfo(&self, fn_index: u32, pc: u32, key_atom: u32): ?LowGlobalInfo
    /// Live `ShapeSpace` classification of `shape_id`.
    ShapeKind(&self, shape_id: u32): LowShapeKind
    /// Validates an object boilerplate shape id from `ShapeSpace` for `AllocObject`, or none.
    ObjectBoilerplateShape(&self, blueprint_shape: u32): ?u32
    /// Inline `BrandSlot` accessor feedback for `(fn_index, pc)`, or none.
    BrandAccessor(&self, fn_index: u32, pc: u32): ?LowBrandAccessor
    /// The unshadowed intrinsic TypedArray length path, if observed.
    ViewLength(&self, key_atom: u32, entry: &ic.PropIcEntry): ?LowViewLength
    /// Direct JS fast-entry descriptor for non-inlined target `target`, or none.
    JsFastTarget(&self, target: u32): ?LowJsFast
    /// Live `Atomics` call-site feedback for `(fn_index, pc)`, or none.
    AtomicsFeedback(&self, fn_index: u32, pc: u32): ?LowAtomicsInfo
    /// Public string cage index for interned atom `atom_id` (J5 `ConstIndex32`), or none.
    PublicAtom(&self, atom_id: u32): ?u32
    /// Guarded `SharedArrayBuffer` data-cage descriptor for TypedArray keyed site `(fn_index, pc)`, or none.
    DataBufferFeedback(&self, fn_index: u32, pc: u32): ?LowDataBufferInfo
    /// True iff `shape_id` is a valid `InstanceSharedArrayBuffer` shape in `ShapeSpace`.
    IsSharedArrayBufferShape(&self, shape_id: u32): bool
    /// True iff `shape_id` is a valid unshared `InstanceArrayBuffer` shape in `ShapeSpace`.
    IsArrayBufferShape(&self, shape_id: u32): bool
    /// Verified inline-capture metadata for child closure `child_fn_index`, or none.
    ClosureDesc(&self, child_fn_index: u32): ?LowClosureDesc from self
    /// Live realm VC2/VC3 prototype-chain validity cell guarding `PropKindAddInline` on `(shape_id, key_atom)`.
    /// or `BuildNoCell` when absent.
    AddInlineProtoCell(&self, shape_id: u32, key_atom: u32): u32
    /// Tiny pure Wasm-IR leaf body eligible for inline Helios IR lowering at `(fn_index, pc)`, or none.
    WasmInlineSite(&self, fn_index: u32, pc: u32): ?LowWasmInlineBody
}

/// Generated rows without cluster tables: every chain empty, every shape exotic (so nothing is shape-checked),
/// no live feedback tables or host descriptors.
export struct LowStubSource {
    /// Unused; the source holds no per-cluster state.
    export unused: u8
}

impl LowSource for LowStubSource {
    Rows(&self, op: ops.Op): ?LowRows {
        return LowRowsFor(op)
    }

    Record(&self, kind: u8, index: u32): ic.StubRecord {
        return LowGenericRecord(kind)
    }

    Exotic(&self, shape: u32): bool {
        return true
    }

    NativeBase(&self): u32 {
        return LowNoOrdinal
    }

    HostFast(&self, target: u32): ?LowHostFast {
        return none
    }

    HostEntry(&self, entry: u32): ?LowHostFast {
        return none
    }

    RayPropSite(&self, fn_index: u32, pc: u32, key_atom: u32): ?ic.PropIcSite {
        _ = fn_index
        _ = pc
        _ = key_atom
        return none
    }

    RayKeyedSite(&self, fn_index: u32, pc: u32): ?ic.KeyedIcSite {
        _ = fn_index
        _ = pc
        return none
    }

    PackedPushSite(&self): ?ic.PackedPush {
        return none
    }

    GlobalInfo(&self, fn_index: u32, pc: u32, key_atom: u32): ?LowGlobalInfo {
        _ = fn_index
        _ = pc
        _ = key_atom
        return none
    }

    ShapeKind(&self, shape_id: u32): LowShapeKind {
        _ = shape_id
        return LowShapeKind.Unknown
    }

    ObjectBoilerplateShape(&self, blueprint_shape: u32): ?u32 {
        _ = blueprint_shape
        return none
    }

    ViewLength(&self, key_atom: u32, entry: &ic.PropIcEntry): ?LowViewLength {
        _ = key_atom
        _ = entry
        return none
    }

    BrandAccessor(&self, fn_index: u32, pc: u32): ?LowBrandAccessor {
        _ = fn_index
        _ = pc
        return none
    }

    JsFastTarget(&self, target: u32): ?LowJsFast {
        _ = target
        return none
    }

    AtomicsFeedback(&self, fn_index: u32, pc: u32): ?LowAtomicsInfo {
        _ = fn_index
        _ = pc
        return none
    }

    PublicAtom(&self, atom_id: u32): ?u32 {
        _ = atom_id
        return none
    }

    DataBufferFeedback(&self, fn_index: u32, pc: u32): ?LowDataBufferInfo {
        _ = fn_index
        _ = pc
        return none
    }

    IsSharedArrayBufferShape(&self, shape_id: u32): bool {
        _ = shape_id
        return false
    }

    IsArrayBufferShape(&self, shape_id: u32): bool {
        _ = shape_id
        return false
    }

    ClosureDesc(&self, child_fn_index: u32): ?LowClosureDesc from self {
        _ = child_fn_index
        return none
    }

    AddInlineProtoCell(&self, shape_id: u32, key_atom: u32): u32 {
        _ = shape_id
        _ = key_atom
        return BuildNoCell
    }

    WasmInlineSite(&self, fn_index: u32, pc: u32): ?LowWasmInlineBody {
        _ = fn_index
        _ = pc
        return none
    }
}

/// The generic record of stub kind `kind`: the end of every chain.
export LowGenericRecord(kind: u8): ic.StubRecord {
    return ic.StubRecord(
        next: ic.GenericStub,
        template: ic.UncompiledTemplate,
        ops: 0,
        case_id: ic.CaseGeneric,
        kind: kind,
        op_count: 0,
        param_count: 0,
        chain_len: 0,
        params: [0; ic.MaxStubParams],
    )
}
