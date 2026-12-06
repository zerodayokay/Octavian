// Why: Spectrum IC cases must compile into canonical wire ops, attach safely to StubTable chains, pass wire-equivalence checks, and execute via an op-list interpreter.
// What: Layer, MaxChainStubs, MaxStubRegs, MaxAttachProtoHops, wire tag constants, BadIcCase, AttachOutcomeKind, AttachOutcome, CompiledIcCase, CompileIcCase, CompileIcOpCases, VerifyIcStubX7, VerifyIcStubInTableX7, AttachGetNamed, AttachSetNamed, AttachGetKeyed, AttachSetKeyed, AttachHasKeyed, ExecIcStub, and RunIcChain.
// How: encodes Spectrum sem.StepOp sequences into 3-byte+operand wire bytecode, verifies published StubRecord op lists against fresh compiles, and executes chains lock-free with up to 4 polymorphic stubs before switching to MegamorphicStub.

import ic
import oct_base.bits
import oct_front.spectrum.build
import oct_front.spectrum.gens
import oct_front.spectrum.ops
import oct_front.spectrum.sem
import oct_heap.cage
import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.exotic
import oct_object.prop
import oct_object.shape
import rt
import runtime
import std.atomic

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + ic.Layer() + gens.Layer() + rt.Layer() + runtime.Layer()
}

/// Maximum number of stubs chained at one site before switching to megamorphic.
export const MaxChainStubs: u32 = 4

/// Maximum number of virtual stub registers r0..r7 used during one stub run.
export const MaxStubRegs: int = 8

/// Maximum prototype-chain walk depth allowed for an IC stub.
export const MaxAttachProtoHops: int = 8

/// Sentinel stub register byte indicating a step writes no register output.
export const NoStubReg: u8 = 0xFF

/// Wire operand tag for stub register `r0..r7`.
export const WireTagReg: u8 = 0x00

/// Wire operand tag for incoming instruction input operand `0..3`.
export const WireTagOperand: u8 = 0x40

/// Wire operand tag for constant parameter `StubRecord.params[0..4]`.
export const WireTagParam: u8 = 0x80

const WireTagMask: u8 = 0xC0
const WireIndexMask: u8 = 0x3F
const MaxOperandInputs: int = 4
const MaxValueIds: int = 256
const UnassignedVal: u8 = 0xFF

/// Invalid or unsupported Spectrum IC case specification.
export error BadIcCase

/// Error set returned when compiling a Spectrum IC case to wire bytes.
export type AttachCompileError = BadIcCase | OutOfMemory

/// Outcome of an IC miss attachment attempt.
export enum AttachOutcomeKind: u8 {
    /// Stub was compiled and CAS-appended to the site chain.
    Attached
    /// Site is megamorphic or exceeded MaxChainStubs and switched to MegamorphicStub.
    Megamorphic
    /// Stub table or op pool is full; site was left unchanged.
    TableFull
    /// Operands or object state did not satisfy any IC case of the operation.
    Refused
}

/// Result of attempting to attach a stub at an IC site.
export struct AttachOutcome {
    /// Whether the attach succeeded, went megamorphic, hit table full, or refused.
    export kind: AttachOutcomeKind
    /// Stub record index when `kind == Attached`; `MegamorphicStub` when megamorphic; `GenericStub` otherwise.
    export stub_index: u32
    /// Attached Spectrum case index when `kind == Attached`; `CaseGeneric` or `CaseMegamorphic` otherwise.
    export case_id: u16
}

// Closed 45-entry StepOp wire table matching engine/jit/icc/ops.mk byte-for-byte.
const IcStepOps: [45]sem.StepOp = [
    sem.StepOp.GuardInt32,
    sem.StepOp.GuardDouble,
    sem.StepOp.GuardNumber,
    sem.StepOp.GuardString,
    sem.StepOp.GuardObject,
    sem.StepOp.GuardSymbol,
    sem.StepOp.GuardBigInt,
    sem.StepOp.GuardShape,
    sem.StepOp.GuardElemsKind,
    sem.StepOp.GuardBrandRange,
    sem.StepOp.GuardInBounds,
    sem.StepOp.GuardValid,
    sem.StepOp.GuardTrue,
    sem.StepOp.GuardFalse,
    sem.StepOp.GuardNullish,
    sem.StepOp.GuardSame,
    sem.StepOp.GuardUndefined,
    sem.StepOp.GuardNull,
    sem.StepOp.GuardBool,
    sem.StepOp.LoadShape,
    sem.StepOp.LoadProtoOf,
    sem.StepOp.LoadProtoHops,
    sem.StepOp.LoadSlot,
    sem.StepOp.LoadOverflow,
    sem.StepOp.LoadElems,
    sem.StepOp.LoadLength,
    sem.StepOp.LoadElem,
    sem.StepOp.LoadCodeIndex,
    sem.StepOp.LoadMember,
    sem.StepOp.StrLen16,
    sem.StepOp.Intrinsic,
    sem.StepOp.BoxInt32,
    sem.StepOp.BoxUint32,
    sem.StepOp.Undefined,
    sem.StepOp.Null,
    sem.StepOp.TrueVal,
    sem.StepOp.FalseVal,
    sem.StepOp.MovVal,
    sem.StepOp.StoreSlot,
    sem.StepOp.StoreOverflow,
    sem.StepOp.StoreElem,
    sem.StepOp.StoreMember,
    sem.StepOp.SetShape,
    sem.StepOp.CallJs,
    sem.StepOp.ReturnVal,
]

/// Maps a Spectrum `StepOp` to its canonical IC wire byte, or none if outside the IC stub vocabulary.
export StepOpToWireByte(op: sem.StepOp): ?u8 {
    for i in 0..IcStepOps.Len() {
        if IcStepOps[i] == op {
            return some(Trunc[u8](i))
        }
    }
    return none
}

/// Maps an IC wire byte back to its Spectrum `StepOp`, or none on an unknown tag (G1).
export StepOpFromWireByte(raw: u8): ?sem.StepOp {
    idx := Cast[int](raw)
    if idx < 0 || idx >= IcStepOps.Len() {
        return none
    }
    return some(IcStepOps[idx])
}

/// Compiled wire representation of one Spectrum IC case.
export view struct CompiledIcCase {
    /// Operation that owns this case.
    export op: ops.Op
    /// Zero-based Spectrum case id (< ic.CaseMegamorphic).
    export case_id: u16
    /// Number of encoded run steps (<= ic.MaxStubOps).
    export op_count: u8
    /// Number of stub parameters recorded by ParamStep (<= ic.MaxStubParams).
    export param_count: u8
    /// Number of stub registers used (<= MaxStubRegs).
    export reg_count: u8
    /// Canonical wire op list bytes.
    wire_buf: List[u8]
}

/// Returns the canonical wire op bytes of this compiled case.
export CompiledIcCase.Wire(&self): []u8 {
    return self.wire_buf.Items()
}

// Returns true when Row operand `i` is written by the instruction.
IsWrittenOperand(row: &sem.OperandRow, i: int): bool {
    return (row.write_mask & (u8(1) << Trunc[u8](i))) != 0
}

// Returns true when Row operand `i` is an input (read, not a feedback slot or jump offset).
IsInputOperand(row: &sem.OperandRow, i: int): bool {
    k := row.operands[i]
    return !IsWrittenOperand(row, i) && k != sem.OperandKind.Slot && k != sem.OperandKind.Jump
}

// Maps a Sem operand `Val` to its 0-based input operand index (0=receiver, 1=key, 2=value), or -1.
BoundInputIndex(row: &sem.OperandRow, v: sem.Val): int {
    if !v.is_operand || v.operand >= row.operand_count {
        return -1
    }
    target := Cast[int](v.operand)
    if !IsInputOperand(row, target) {
        return -1
    }
    var n := 0
    for k in 0..target {
        if IsInputOperand(row, k) {
            n += 1
        }
    }
    return n
}

// Returns true when a run step emits no stub register destination.
StepHasNoDst(op: sem.StepOp): bool {
    return match op {
        .ReturnVal | .CallJs | .GuardValid | .GuardSame { true }
        _ { false }
    }
}

/// Compiles `case_id` of Spectrum operation `op` into canonical IC wire bytes, enforcing
/// limits (case_id < 0xFFFE, <= 32 ops, <= 5 params, <= 8 stub registers).
export CompileIcCase(a: &Arena, op: ops.Op, case_id: u16): AttachCompileError!CompiledIcCase from a {
    if case_id >= ic.CaseMegamorphic {
        fail BadIcCase
    }
    var s := sem.Sem.New(a)
    build.Build(mut s, op)
    if s.Failed() {
        fail BadIcCase
    }
    cases := s.Cases()
    cid := Cast[int](case_id)
    if cid < 0 || cid >= cases.Len() {
        fail BadIcCase
    }
    c := cases[cid]
    if !c.is_ic || !c.terminated {
        fail BadIcCase
    }

    row := ops.OpMetaOf(op)
    steps := s.Steps()
    var param_slot: [MaxValueIds]u8 = [UnassignedVal; MaxValueIds]
    var reg_slot: [MaxValueIds]u8 = [UnassignedVal; MaxValueIds]
    var param_count: int = 0
    var reg_count: int = 0
    var op_count: int = 0
    var wire := List[u8].New(a)

    for st in steps {
        if st.case_id != case_id {
            continue
        }
        if st.op == sem.StepOp.AttachStep {
            continue
        }
        if st.op == sem.StepOp.ParamStep {
            if param_count >= ic.MaxStubParams {
                fail BadIcCase
            }
            vid := Cast[int](st.result.id)
            if vid < 0 || vid >= MaxValueIds {
                fail BadIcCase
            }
            param_slot[vid] = Trunc[u8](param_count)
            param_count += 1
            continue
        }

        if op_count >= ic.MaxStubOps {
            fail BadIcCase
        }
        raw_op := StepOpToWireByte(st.op) else {
            fail BadIcCase
        }
        var dst := NoStubReg
        if !StepHasNoDst(st.op) {
            if reg_count >= MaxStubRegs {
                fail BadIcCase
            }
            vid := Cast[int](st.result.id)
            if vid < 0 || vid >= MaxValueIds {
                fail BadIcCase
            }
            dst = Trunc[u8](reg_count)
            reg_slot[vid] = dst
            reg_count += 1
        }
        argc := Cast[int](st.arg_count)
        if argc < 0 || argc > MaxOperandInputs {
            fail BadIcCase
        }
        try wire.Push(raw_op)
        try wire.Push(dst)
        try wire.Push(Trunc[u8](argc))

        for j in 0..argc {
            v := st.args[j]
            var encoded: u8 = 0
            if v.is_operand {
                in_idx := BoundInputIndex(&row, v)
                if in_idx < 0 || in_idx >= MaxOperandInputs {
                    fail BadIcCase
                }
                encoded = WireTagOperand | Trunc[u8](in_idx)
            } else if v.is_param {
                vid := Cast[int](v.id)
                if vid < 0 || vid >= MaxValueIds || param_slot[vid] == UnassignedVal {
                    fail BadIcCase
                }
                encoded = WireTagParam | param_slot[vid]
            } else {
                vid := Cast[int](v.id)
                if vid < 0 || vid >= MaxValueIds || reg_slot[vid] == UnassignedVal {
                    fail BadIcCase
                }
                encoded = WireTagReg | reg_slot[vid]
            }
            try wire.Push(encoded)
        }
        op_count += 1
    }

    if op_count == 0 {
        fail BadIcCase
    }
    return CompiledIcCase(
        op: op,
        case_id: case_id,
        op_count: Trunc[u8](op_count),
        param_count: Trunc[u8](param_count),
        reg_count: Trunc[u8](reg_count),
        wire_buf: wire,
    )
}

/// Compiles every IC case of `op` in definition order.
export CompileIcOpCases(a: &Arena, op: ops.Op): AttachCompileError!List[CompiledIcCase] from a {
    var s := sem.Sem.New(a)
    build.Build(mut s, op)
    if s.Failed() {
        fail BadIcCase
    }
    cases := s.Cases()
    var out := List[CompiledIcCase].New(a)
    for i in 0..cases.Len() {
        if cases[i].is_ic {
            c := try CompileIcCase(a, op, Trunc[u16](i))
            try out.Push(c)
        }
    }
    return out
}

/// Wire-equivalence check: verifies that `rec` and its op-pool bytes in `ops_pool` match a fresh
/// recording of `(op, rec.case_id)` byte-for-byte without panicking.
export VerifyIcStubX7(a: &Arena, op: ops.Op, rec: &ic.StubRecord, ops_pool: []u8): bool {
    compiled := CompileIcCase(a, op, rec.case_id) else {
        return false
    }
    if rec.op_count != compiled.op_count || rec.param_count != compiled.param_count {
        return false
    }
    wire := compiled.Wire()
    start := Cast[int](rec.ops)
    if start < 0 || start + wire.Len() > ops_pool.Len() {
        return false
    }
    for i in 0..wire.Len() {
        if ops_pool[start + i] != wire[i] {
            return false
        }
    }
    return true
}

/// X7 check against a live `StubTable` using `table.OpByte(...)`.
export VerifyIcStubInTableX7(a: &Arena, op: ops.Op, table: &ic.StubTable, rec: &ic.StubRecord): bool {
    compiled := CompileIcCase(a, op, rec.case_id) else {
        return false
    }
    if rec.op_count != compiled.op_count || rec.param_count != compiled.param_count {
        return false
    }
    wire := compiled.Wire()
    for i in 0..wire.Len() {
        if table.OpByte(rec.ops +% Trunc[u32](i)) != wire[i] {
            return false
        }
    }
    return true
}

// Appends a compiled IC stub with `params` to `(table, head)` respecting CT7.3's 4-stub limit and CT7.7's CAS.
PublishCompiledStub(
    table: &ic.StubTable,
    head: &atomic.Atomic[u32],
    compiled: &CompiledIcCase,
    params: []u64,
): AttachOutcome {
    if params.Len() != Cast[int](compiled.param_count) {
        return AttachOutcome(kind: AttachOutcomeKind.Refused, stub_index: ic.GenericStub, case_id: ic.CaseGeneric)
    }
    cur := ic.LoadHead(head)
    if cur == ic.MegamorphicStub {
        return AttachOutcome(kind: AttachOutcomeKind.Megamorphic, stub_index: ic.MegamorphicStub, case_id: ic.CaseMegamorphic)
    }
    if ic.IsStubIndex(cur) && u32(table.Record(cur).chain_len) >= MaxChainStubs {
        _ = table.Replace(head, cur, ic.MegamorphicStub)
        return AttachOutcome(kind: AttachOutcomeKind.Megamorphic, stub_index: ic.MegamorphicStub, case_id: ic.CaseMegamorphic)
    }
    idx := table.Append(head, compiled.case_id, compiled.op_count, compiled.Wire(), params, MaxChainStubs) else err {
        return match err {
            ic.ChainFull {
                _ = table.Replace(head, ic.LoadHead(head), ic.MegamorphicStub)
                AttachOutcome(kind: AttachOutcomeKind.Megamorphic, stub_index: ic.MegamorphicStub, case_id: ic.CaseMegamorphic)
            }
            ic.Megamorphic {
                AttachOutcome(kind: AttachOutcomeKind.Megamorphic, stub_index: ic.MegamorphicStub, case_id: ic.CaseMegamorphic)
            }
            OutOfMemory {
                AttachOutcome(kind: AttachOutcomeKind.TableFull, stub_index: ic.GenericStub, case_id: ic.CaseGeneric)
            }
            ic.BadStub {
                AttachOutcome(kind: AttachOutcomeKind.Refused, stub_index: ic.GenericStub, case_id: ic.CaseGeneric)
            }
        }
    }
    return AttachOutcome(kind: AttachOutcomeKind.Attached, stub_index: idx, case_id: compiled.case_id)
}

// Checks whether the site head is already megamorphic or at chain capacity (switching it to megamorphic).
PrecheckAttachSite(table: &ic.StubTable, head: &atomic.Atomic[u32]): bool {
    cur := ic.LoadHead(head)
    if cur == ic.MegamorphicStub {
        return false
    }
    if ic.IsStubIndex(cur) && u32(table.Record(cur).chain_len) >= MaxChainStubs {
        _ = table.Replace(head, cur, ic.MegamorphicStub)
        return false
    }
    return true
}

// Returns true when object `obj` is eligible for a plain shape-guarded property IC (not exotic-get, dictionary,
// proxy, mapped arguments, WindowProxy, module namespace, or shared-heap objects requiring A9/A13 paths).
IsPlainIcShape(rec: &trusted.ShapeRecord): bool {
    if (rec.flags & (shape.ShapeFlagDictionary | shape.ShapeFlagExoticGet | shape.ShapeFlagUnstable)) != 0 {
        return false
    }
    if rec.instance_type == cell.InstanceProxy ||
        rec.instance_type == cell.InstanceMappedArguments ||
        rec.instance_type == cell.InstanceWindowProxy ||
        rec.instance_type == cell.InstanceModuleNamespace ||
        rec.instance_type == exotic.InstanceSharedStruct ||
        rec.instance_type == exotic.InstanceSharedArray ||
        rec.instance_type == exotic.InstanceMutex ||
        rec.instance_type == exotic.InstanceCondition {
        return false
    }
    return true
}

HasValidObjectHeader(bt: &trusted.BlockTable, obj: u32): bool {
    return obj != 0 && bt.CheckCellAccess(obj, cage.OffShapeId, 4, cage.ObjectHeaderBytes) == cage.Hv4Status.Ok
}

IsValidSlotRange(bt: &trusted.BlockTable, obj: u32, byte_off: u64, cell_size: u64): bool {
    if obj == 0 || (byte_off & 7) != 0 || byte_off < cage.ObjectHeaderBytes || cell_size < cage.ObjectHeaderBytes || byte_off > cell_size || (cell_size -% byte_off) < 8 {
        return false
    }
    return bt.CheckCellAccess(obj, byte_off, 8, cell_size) == cage.Hv4Status.Ok
}

IsValidWindowProxyShapeRec(rec: &trusted.ShapeRecord): bool {
    return rec.IsValid() &&
        rec.instance_type == exotic.InstanceWindowProxy &&
        u32(rec.internal_words) == exotic.WindowProxyInternalWords &&
        rec.inline_cap == 0 &&
        (rec.flags & shape.ShapeFlagExoticGet) != 0 &&
        (rec.flags & shape.ShapeFlagDictionary) == 0
}

// Evaluates own inline data property lookup for `GetNamed` / `SetNamed` / `HasKeyed`.
// Returns `(shape_id, byte_offset, attrs)` when the property is an inline fast data slot.
FindOwnInlineData(env: &runtime.Env, obj: u32, key: prop.PropertyKey): ?(shape_id: u32, byte_off: u64, attrs: u8) {
    cells := env.s.Cells()
    if !HasValidObjectHeader(cells.bt, obj) {
        return none
    }
    sid := cells.bt.CellLoadShapeId(cells.c, obj, cage.ObjectHeaderBytes)
    rec := env.ss.GetShape(sid)
    if !IsPlainIcShape(&rec) {
        return none
    }
    k := match key {
        .Named(k) { k }
        .Index(i: _) { return none }
    }
    // Array `length` is an internal word (E10), never an inline shape slot.
    if rec.instance_type == shape.InstanceArray && k.word == word.EncodeStringUnchecked(env.names.length) {
        return none
    }
    found := env.ss.LookupOwn(sid, &rec, k.Index(), k.hash).found else {
        return none
    }
    if (found.attrs & shape.AttrAccessor) != 0 {
        return none
    }
    loc := shape.ResolveSlot(&rec, found.slot)
    if !loc.is_inline {
        return none
    }
    return some((shape_id: sid, byte_off: loc.inline_byte_offset, attrs: found.attrs))
}

// Evaluates own inline field lookup on a SharedStruct for `GetNamed` `shared-struct-get`.
FindSharedStructInlineData(env: &runtime.Env, obj: u32, key: prop.PropertyKey): ?(shape_id: u32, byte_off: u64) {
    cells := env.s.Cells()
    if !HasValidObjectHeader(cells.bt, obj) {
        return none
    }
    sid := cells.bt.CellLoadShapeId(cells.c, obj, cage.ObjectHeaderBytes)
    rec := env.ss.GetShape(sid)
    if rec.instance_type != exotic.InstanceSharedStruct {
        return none
    }
    if (rec.flags & (shape.ShapeFlagDictionary | shape.ShapeFlagExoticGet | shape.ShapeFlagUnstable)) != 0 {
        return none
    }
    k := match key {
        .Named(k) { k }
        .Index(i: _) { return none }
    }
    found := env.ss.LookupOwn(sid, &rec, k.Index(), k.hash).found else {
        return none
    }
    if (found.attrs & shape.AttrAccessor) != 0 {
        return none
    }
    loc := shape.ResolveSlot(&rec, found.slot)
    if !loc.is_inline {
        return none
    }
    return some((shape_id: sid, byte_off: loc.inline_byte_offset))
}

// Evaluates WindowProxy forwarding target + same-origin/access check + inline slot lookup (`EX9`, `PR4`, `06 11.3`).
FindWindowProxyTargetSlot(
    env: &runtime.Env,
    wp_val: word.Value,
    key: prop.PropertyKey,
    for_write: bool,
): ?(wp_shape_id: u32, win_shape_id: u32, win_byte_off: u64) {
    if !word.IsObject(wp_val) {
        return none
    }
    wp_idx := word.RefIndex(wp_val)
    cells := env.s.Cells()
    if !HasValidObjectHeader(cells.bt, wp_idx) {
        return none
    }
    wp_sid := cells.bt.CellLoadShapeId(cells.c, wp_idx, cage.ObjectHeaderBytes)
    wp_rec := env.ss.GetShape(wp_sid)
    if !IsValidWindowProxyShapeRec(&wp_rec) {
        return none
    }
    if !IsValidSlotRange(cells.bt, wp_idx, exotic.OffWindowProxyTarget, exotic.WindowProxyCellSize) {
        return none
    }
    win_val := cells.bt.CellLoadValue(cells.c, wp_idx, exotic.WindowProxyCellSize, exotic.OffWindowProxyTarget)
    if !word.IsObject(win_val) {
        return none
    }
    win_idx := word.RefIndex(win_val)
    if !HasValidObjectHeader(cells.bt, win_idx) {
        return none
    }
    win_sid := cells.bt.CellLoadShapeId(cells.c, win_idx, cage.ObjectHeaderBytes)
    win_rec := env.ss.GetShape(win_sid)
    if !win_rec.IsValid() || win_rec.instance_type == exotic.InstanceWindowProxy {
        return none
    }
    if !env.realm.CheckSubspaceAccess(win_rec.realm_subspace, wp_val, win_val) {
        return none
    }
    slot := FindOwnInlineData(env, win_idx, key) else {
        return none
    }
    if for_write && (slot.attrs & shape.AttrWritable) == 0 {
        return none
    }
    return some((wp_shape_id: wp_sid, win_shape_id: slot.shape_id, win_byte_off: slot.byte_off))
}

/// Attempts to attach a `GetNamed` IC stub (`own-inline-slot`, `shared-struct-get`, or `window-proxy-get`) at
/// `(table, head)` for `(receiver, atom)`. For `proto-inline-slot` (case 1), call `AttachGetNamedProto`.
export AttachGetNamed(
    a: &Arena,
    env: &runtime.Env,
    table: &ic.StubTable,
    head: &atomic.Atomic[u32],
    receiver: word.Value,
    atom: u32,
): AttachOutcome {
    if !PrecheckAttachSite(table, head) {
        return AttachOutcome(kind: AttachOutcomeKind.Megamorphic, stub_index: ic.MegamorphicStub, case_id: ic.CaseMegamorphic)
    }
    if !word.IsObject(receiver) {
        return AttachOutcome(kind: AttachOutcomeKind.Refused, stub_index: ic.GenericStub, case_id: ic.CaseGeneric)
    }
    key := prop.AtomPropertyKey(env.s.Cells(), atom)
    if slot := FindOwnInlineData(env, word.RefIndex(receiver), key) {
        compiled := CompileIcCase(a, ops.Op.GetNamed, 0) else {
            return AttachOutcome(kind: AttachOutcomeKind.Refused, stub_index: ic.GenericStub, case_id: ic.CaseGeneric)
        }
        params: [2]u64 = [u64(slot.shape_id), slot.byte_off]
        return PublishCompiledStub(table, head, &compiled, params[..])
    }
    if sslot := FindSharedStructInlineData(env, word.RefIndex(receiver), key) {
        compiled := CompileIcCase(a, ops.Op.GetNamed, 2) else {
            return AttachOutcome(kind: AttachOutcomeKind.Refused, stub_index: ic.GenericStub, case_id: ic.CaseGeneric)
        }
        params: [2]u64 = [u64(sslot.shape_id), sslot.byte_off]
        return PublishCompiledStub(table, head, &compiled, params[..])
    }
    if wp_slot := FindWindowProxyTargetSlot(env, receiver, key, false) {
        compiled := CompileIcCase(a, ops.Op.GetNamed, 3) else {
            return AttachOutcome(kind: AttachOutcomeKind.Refused, stub_index: ic.GenericStub, case_id: ic.CaseGeneric)
        }
        params: [4]u64 = [u64(wp_slot.wp_shape_id), exotic.OffWindowProxyTarget, u64(wp_slot.win_shape_id), wp_slot.win_byte_off]
        return PublishCompiledStub(table, head, &compiled, params[..])
    }
    return AttachOutcome(kind: AttachOutcomeKind.Refused, stub_index: ic.GenericStub, case_id: ic.CaseGeneric)
}

/// Attempts to attach a `SetNamed` IC stub (`own-inline-slot-set` or `window-proxy-set`) at `(table, head)` for
/// `(receiver, atom)`. Refuses `SharedStruct` / `SharedArray` so writes never bypass `A13` + `04 3.2`.
export AttachSetNamed(
    a: &Arena,
    env: &runtime.Env,
    table: &ic.StubTable,
    head: &atomic.Atomic[u32],
    receiver: word.Value,
    atom: u32,
): AttachOutcome {
    if !PrecheckAttachSite(table, head) {
        return AttachOutcome(kind: AttachOutcomeKind.Megamorphic, stub_index: ic.MegamorphicStub, case_id: ic.CaseMegamorphic)
    }
    if !word.IsObject(receiver) {
        return AttachOutcome(kind: AttachOutcomeKind.Refused, stub_index: ic.GenericStub, case_id: ic.CaseGeneric)
    }
    key := prop.AtomPropertyKey(env.s.Cells(), atom)
    if slot := FindOwnInlineData(env, word.RefIndex(receiver), key) {
        // Writability is part of the shape (VC5), so only writable slots may attach a store stub.
        if (slot.attrs & shape.AttrWritable) == 0 {
            return AttachOutcome(kind: AttachOutcomeKind.Refused, stub_index: ic.GenericStub, case_id: ic.CaseGeneric)
        }
        compiled := CompileIcCase(a, ops.Op.SetNamed, 0) else {
            return AttachOutcome(kind: AttachOutcomeKind.Refused, stub_index: ic.GenericStub, case_id: ic.CaseGeneric)
        }
        params: [2]u64 = [u64(slot.shape_id), slot.byte_off]
        return PublishCompiledStub(table, head, &compiled, params[..])
    }
    if wp_slot := FindWindowProxyTargetSlot(env, receiver, key, true) {
        compiled := CompileIcCase(a, ops.Op.SetNamed, 1) else {
            return AttachOutcome(kind: AttachOutcomeKind.Refused, stub_index: ic.GenericStub, case_id: ic.CaseGeneric)
        }
        params: [4]u64 = [u64(wp_slot.wp_shape_id), exotic.OffWindowProxyTarget, u64(wp_slot.win_shape_id), wp_slot.win_byte_off]
        return PublishCompiledStub(table, head, &compiled, params[..])
    }
    return AttachOutcome(kind: AttachOutcomeKind.Refused, stub_index: ic.GenericStub, case_id: ic.CaseGeneric)
}

// Checks whether `obj` has a dense lattice elements store eligible for keyed element ICs.
CheckDenseElemsShape(env: &runtime.Env, obj: u32, for_write: bool): ?u32 {
    cells := env.s.Cells()
    if !HasValidObjectHeader(cells.bt, obj) {
        return none
    }
    sid := cells.bt.CellLoadShapeId(cells.c, obj, cage.ObjectHeaderBytes)
    rec := env.ss.GetShape(sid)
    if !IsPlainIcShape(&rec) {
        return none
    }
    if for_write && (rec.flags & shape.ShapeFlagFrozen) != 0 {
        return none
    }
    if for_write && rec.instance_type == shape.InstanceArray && (rec.flags & shape.ShapeFlagLengthReadOnly) != 0 {
        return none
    }
    kind := cells.bt.CellLoadAux8(cells.c, obj, cage.ObjectHeaderBytes) & cage.KindMask
    if !elements.IsLatticeKind(kind) {
        return none
    }
    return some(sid)
}

/// Attempts to attach a `GetKeyed` IC stub (`dense-element-get`) at `(table, head)` for `(receiver, key)`.
export AttachGetKeyed(
    a: &Arena,
    env: &runtime.Env,
    table: &ic.StubTable,
    head: &atomic.Atomic[u32],
    receiver: word.Value,
    key: word.Value,
): AttachOutcome {
    if !PrecheckAttachSite(table, head) {
        return AttachOutcome(kind: AttachOutcomeKind.Megamorphic, stub_index: ic.MegamorphicStub, case_id: ic.CaseMegamorphic)
    }
    if !word.IsObject(receiver) || !word.IsInt32(key) || word.UnboxInt32(key) < 0 {
        return AttachOutcome(kind: AttachOutcomeKind.Refused, stub_index: ic.GenericStub, case_id: ic.CaseGeneric)
    }
    sid := CheckDenseElemsShape(env, word.RefIndex(receiver), false) else {
        return AttachOutcome(kind: AttachOutcomeKind.Refused, stub_index: ic.GenericStub, case_id: ic.CaseGeneric)
    }
    compiled := CompileIcCase(a, ops.Op.GetKeyed, 0) else {
        return AttachOutcome(kind: AttachOutcomeKind.Refused, stub_index: ic.GenericStub, case_id: ic.CaseGeneric)
    }
    params: [1]u64 = [u64(sid)]
    return PublishCompiledStub(table, head, &compiled, params[..])
}

/// Attempts to attach a `SetKeyed` IC stub (`dense-element-set`) at `(table, head)` for `(receiver, key)`.
export AttachSetKeyed(
    a: &Arena,
    env: &runtime.Env,
    table: &ic.StubTable,
    head: &atomic.Atomic[u32],
    receiver: word.Value,
    key: word.Value,
): AttachOutcome {
    if !PrecheckAttachSite(table, head) {
        return AttachOutcome(kind: AttachOutcomeKind.Megamorphic, stub_index: ic.MegamorphicStub, case_id: ic.CaseMegamorphic)
    }
    if !word.IsObject(receiver) || !word.IsInt32(key) || word.UnboxInt32(key) < 0 {
        return AttachOutcome(kind: AttachOutcomeKind.Refused, stub_index: ic.GenericStub, case_id: ic.CaseGeneric)
    }
    sid := CheckDenseElemsShape(env, word.RefIndex(receiver), true) else {
        return AttachOutcome(kind: AttachOutcomeKind.Refused, stub_index: ic.GenericStub, case_id: ic.CaseGeneric)
    }
    compiled := CompileIcCase(a, ops.Op.SetKeyed, 0) else {
        return AttachOutcome(kind: AttachOutcomeKind.Refused, stub_index: ic.GenericStub, case_id: ic.CaseGeneric)
    }
    params: [1]u64 = [u64(sid)]
    return PublishCompiledStub(table, head, &compiled, params[..])
}

// Finishes `AttachHasKeyed` once `receiver` and `pkey` are ready without crossing a collection point.
FinishAttachHasKeyed(
    a: &Arena,
    env: mut runtime.Env,
    table: &ic.StubTable,
    head: &atomic.Atomic[u32],
    receiver: word.Value,
    pkey: prop.PropertyKey,
): AttachOutcome {
    if !word.IsObject(receiver) {
        return AttachOutcome(kind: AttachOutcomeKind.Refused, stub_index: ic.GenericStub, case_id: ic.CaseGeneric)
    }
    if slot := FindOwnInlineData(&*env, word.RefIndex(receiver), pkey) {
        compiled := CompileIcCase(a, ops.Op.HasKeyed, 0) else {
            return AttachOutcome(kind: AttachOutcomeKind.Refused, stub_index: ic.GenericStub, case_id: ic.CaseGeneric)
        }
        params: [1]u64 = [u64(slot.shape_id)]
        return PublishCompiledStub(table, head, &compiled, params[..])
    }
    if wp_slot := FindWindowProxyTargetSlot(&*env, receiver, pkey, false) {
        compiled := CompileIcCase(a, ops.Op.HasKeyed, 2) else {
            return AttachOutcome(kind: AttachOutcomeKind.Refused, stub_index: ic.GenericStub, case_id: ic.CaseGeneric)
        }
        params: [3]u64 = [u64(wp_slot.wp_shape_id), exotic.OffWindowProxyTarget, u64(wp_slot.win_shape_id)]
        return PublishCompiledStub(table, head, &compiled, params[..])
    }
    if abs := FindAbsentProtoChain(env, word.RefIndex(receiver), pkey) {
        compiled := CompileIcCase(a, ops.Op.HasKeyed, 1) else {
            return AttachOutcome(kind: AttachOutcomeKind.Refused, stub_index: ic.GenericStub, case_id: ic.CaseGeneric)
        }
        params: [2]u64 = [u64(abs.shape_id), u64(abs.chain_cell)]
        return PublishCompiledStub(table, head, &compiled, params[..])
    }
    return AttachOutcome(kind: AttachOutcomeKind.Refused, stub_index: ic.GenericStub, case_id: ic.CaseGeneric)
}

// Finishes `AttachHasKeyed` with `receiver` in temporary 0 and `key` in temporary 1 across ToPropertyKey (CS38).
AttachHasKeyedRooted(
    a: &Arena,
    env: mut runtime.Env,
    temps: &runtime.Temps,
    table: &ic.StubTable,
    head: &atomic.Atomic[u32],
): AttachOutcome {
    pkey_opt := prop.ToPropertyKey(mut *env.s, env.atoms, temps.Load(&*env.vs, 1)) else {
        return AttachOutcome(kind: AttachOutcomeKind.Refused, stub_index: ic.GenericStub, case_id: ic.CaseGeneric)
    }
    pkey := pkey_opt else {
        return AttachOutcome(kind: AttachOutcomeKind.Refused, stub_index: ic.GenericStub, case_id: ic.CaseGeneric)
    }
    return FinishAttachHasKeyed(a, env, table, head, temps.Load(&*env.vs, 0), pkey)
}

/// Attempts to attach a `HasKeyed` IC stub (`own-has-keyed`, `absent-has-keyed`, or `window-proxy-has-keyed`)
/// at `(table, head)` for `(receiver, key)`.
export AttachHasKeyed(
    a: &Arena,
    env: mut runtime.Env,
    table: &ic.StubTable,
    head: &atomic.Atomic[u32],
    receiver: word.Value,
    key: word.Value,
): AttachOutcome {
    if !PrecheckAttachSite(table, head) {
        return AttachOutcome(kind: AttachOutcomeKind.Megamorphic, stub_index: ic.MegamorphicStub, case_id: ic.CaseMegamorphic)
    }
    if !word.IsObject(receiver) || (!word.IsString(key) && !word.IsSymbol(key)) {
        return AttachOutcome(kind: AttachOutcomeKind.Refused, stub_index: ic.GenericStub, case_id: ic.CaseGeneric)
    }
    if pkey := prop.KeyNoAlloc(env.s.Cells(), key) {
        return FinishAttachHasKeyed(a, env, table, head, receiver, pkey)
    }
    init: [2]word.Value = [receiver, key]
    temps := runtime.ReserveTopWith(env, init[..]) else {
        return AttachOutcome(kind: AttachOutcomeKind.Refused, stub_index: ic.GenericStub, case_id: ic.CaseGeneric)
    }
    defer runtime.Release(env, temps)
    return AttachHasKeyedRooted(a, env, &temps, table, head)
}

// Loads a decoded wire argument from stub registers, instruction operands, or stub params.
LoadWireArg(
    raw: u8,
    regs: &[MaxStubRegs]u64,
    operands: []word.Value,
    rec: &ic.StubRecord,
): ?u64 {
    tag := raw & WireTagMask
    idx := Cast[int](raw & WireIndexMask)
    if tag == WireTagReg {
        if idx >= MaxStubRegs {
            return none
        }
        return some(regs[idx])
    }
    if tag == WireTagOperand {
        if idx >= operands.Len() {
            return none
        }
        return some(operands[idx])
    }
    if tag == WireTagParam {
        if idx >= Cast[int](rec.param_count) || idx >= ic.MaxStubParams {
            return none
        }
        return some(rec.Param(Trunc[u8](idx)))
    }
    return none
}

// Helper isolating inline slot store behind `mut ObjectHeap` with no Value local live across the barrier call (CS38).
ExecStoreSlotRaw(env: mut runtime.Env, obj: u32, byte_off: u64, v_bits: u64): bool {
    var h := runtime.HeapOf(mut *env.s)
    if !HasValidObjectHeader(h.Blocks(), obj) {
        return false
    }
    sid := h.ShapeId(obj)
    srec := env.ss.GetShape(sid)
    if !srec.IsValid() || !IsPlainIcShape(&srec) {
        return false
    }
    cell_size := cell.ObjectCellSize(u32(srec.internal_words), u32(srec.inline_cap))
    if !IsValidSlotRange(h.Blocks(), obj, byte_off, cell_size) {
        return false
    }
    return h.StoreValue(obj, cell_size, byte_off, word.Value(v_bits))
}

// Helper isolating in-place lattice element store behind `mut ObjectHeap` (CS38).
ExecStoreElemRaw(env: mut runtime.Env, obj: u32, index: u32, v_bits: u64): bool {
    v := word.Value(v_bits)
    if word.IsSentinel(v) || word.IsInternalSpecial(v) {
        return false
    }
    var h := runtime.HeapOf(mut *env.s)
    if !HasValidObjectHeader(h.Blocks(), obj) {
        return false
    }
    srec := env.ss.GetShape(h.ShapeId(obj))
    if !srec.IsValid() || !IsPlainIcShape(&srec) {
        return false
    }
    sv := elements.ReadStore(&h, obj)
    if !elements.IsLatticeKind(sv.kind) || sv.idx == 0 {
        return false
    }
    if index > sv.len || u64(sv.start) +% u64(index) >= u64(sv.cap) {
        return false
    }
    // Only write in-place when the store's current cell type already holds `v` without widening.
    c := elements.CellOf(sv.kind)
    vc := elements.CellFor(v)
    if c == elements.CellInt32 && vc != elements.CellInt32 {
        return false
    }
    if c == elements.CellDouble && vc != elements.CellInt32 && vc != elements.CellDouble {
        return false
    }
    if c == elements.CellRef32 && vc != elements.CellRef32 {
        return false
    }
    slot := sv.start +% index
    if !elements.WriteSlot(mut h, &sv, slot, v, false) {
        return false
    }
    if index == sv.len {
        var mut_sv := sv
        if !elements.SetStoreLength(&h, mut mut_sv, index +% 1) {
            return false
        }
    }
    return true
}

/// Executes one stub record's wire op list from `table` against `(env, operands)`, returning `some(result)` on hit
/// or `none` on guard failure / malformed wire data (G1).
export ExecIcStub(
    env: mut runtime.Env,
    table: &ic.StubTable,
    rec: &ic.StubRecord,
    operands: []word.Value,
): ?word.Value {
    if rec.case_id >= ic.CaseMegamorphic || Cast[int](rec.op_count) > ic.MaxStubOps || Cast[int](rec.param_count) > ic.MaxStubParams {
        return none
    }
    if rec.op_count == 0 {
        return none
    }
    var regs: [MaxStubRegs]u64 = [0; MaxStubRegs]
    var reg_owners: [MaxStubRegs]u32 = [0; MaxStubRegs]
    var pos := rec.ops
    for _ in 0..Cast[int](rec.op_count) {
        raw_op := table.OpByte(pos)
        dst := table.OpByte(pos +% 1)
        argc := Cast[int](table.OpByte(pos +% 2))
        pos = pos +% 3
        op := StepOpFromWireByte(raw_op) else {
            return none
        }
        if dst != NoStubReg && Cast[int](dst) >= MaxStubRegs {
            return none
        }
        if argc < 0 || argc > MaxOperandInputs {
            return none
        }
        var args: [MaxOperandInputs]u64 = [0; MaxOperandInputs]
        for j in 0..argc {
            arg_b := table.OpByte(pos +% Trunc[u32](j))
            v := LoadWireArg(arg_b, &regs, operands, rec) else {
                return none
            }
            args[j] = v
        }
        pos = pos +% Trunc[u32](argc)

        var out_val: u64 = 0
        var owner_obj: u32 = 0
        match op {
            .GuardObject {
                if argc != 1 || !word.IsObject(word.Value(args[0])) || word.RefIndex(word.Value(args[0])) == 0 {
                    return none
                }
                out_val = u64(word.RefIndex(word.Value(args[0])))
            }
            .GuardInt32 {
                if argc != 1 || !word.IsInt32(word.Value(args[0])) {
                    return none
                }
                out_val = u64(bits.I32Bits(word.UnboxInt32(word.Value(args[0]))))
            }
            .GuardString {
                if argc != 1 || !word.IsString(word.Value(args[0])) || word.RefIndex(word.Value(args[0])) == 0 {
                    return none
                }
                out_val = u64(word.RefIndex(word.Value(args[0])))
            }
            .GuardShape {
                if argc != 2 {
                    return none
                }
                obj := Trunc[u32](args[0])
                cells := env.s.Cells()
                if !HasValidObjectHeader(cells.bt, obj) {
                    return none
                }
                sid := cells.bt.CellLoadShapeId(cells.c, obj, cage.ObjectHeaderBytes)
                if u64(sid) != args[1] {
                    return none
                }
                out_val = u64(obj)
            }
            .GuardValid {
                if argc != 1 {
                    return none
                }
                if !env.realm.IsAssumptionValid(Trunc[u32](args[0])) {
                    return none
                }
            }
            .GuardNullish {
                if argc != 1 {
                    return none
                }
                v := word.Value(args[0])
                if !word.IsNull(v) && !word.IsUndefined(v) {
                    return none
                }
                out_val = v
            }
            .GuardInBounds {
                if argc != 2 || Trunc[u32](args[0]) >= Trunc[u32](args[1]) {
                    return none
                }
                out_val = u64(Trunc[u32](args[0]))
            }
            .LoadShape {
                if argc != 1 {
                    return none
                }
                obj := Trunc[u32](args[0])
                cells := env.s.Cells()
                if !HasValidObjectHeader(cells.bt, obj) {
                    return none
                }
                out_val = u64(cells.bt.CellLoadShapeId(cells.c, obj, cage.ObjectHeaderBytes))
            }
            .LoadProtoHops {
                if argc != 2 {
                    return none
                }
                hops := Cast[int](args[1])
                if hops <= 0 || hops > MaxAttachProtoHops {
                    return none
                }
                cells := env.s.Cells()
                var cur_sid := Trunc[u32](args[0])
                var holder: u32 = 0
                for _ in 0..hops {
                    srec := env.ss.GetShape(cur_sid)
                    if !srec.IsValid() || !IsPlainIcShape(&srec) {
                        return none
                    }
                    p := env.realm.ResolveShapePrototype(&srec, &*env.realm) else {
                        return none
                    }
                    if !word.IsObject(p) {
                        return none
                    }
                    holder = word.RefIndex(p)
                    if !HasValidObjectHeader(cells.bt, holder) {
                        return none
                    }
                    cur_sid = cells.bt.CellLoadShapeId(cells.c, holder, cage.ObjectHeaderBytes)
                }
                out_val = u64(holder)
            }
            .LoadSlot {
                if argc != 2 {
                    return none
                }
                obj := Trunc[u32](args[0])
                byte_off := args[1]
                cells := env.s.Cells()
                if !HasValidObjectHeader(cells.bt, obj) {
                    return none
                }
                sid := cells.bt.CellLoadShapeId(cells.c, obj, cage.ObjectHeaderBytes)
                srec := env.ss.GetShape(sid)
                if !srec.IsValid() {
                    return none
                }
                cell_size := cell.ObjectCellSize(u32(srec.internal_words), u32(srec.inline_cap))
                if !IsValidSlotRange(cells.bt, obj, byte_off, cell_size) {
                    return none
                }
                if srec.instance_type == exotic.InstanceWindowProxy {
                    if !IsValidWindowProxyShapeRec(&srec) || byte_off != exotic.OffWindowProxyTarget {
                        return none
                    }
                    win_val := word.Value(cells.bt.CellLoadValue(cells.c, obj, cell_size, byte_off))
                    if !word.IsObject(win_val) {
                        return none
                    }
                    win_idx := word.RefIndex(win_val)
                    if !HasValidObjectHeader(cells.bt, win_idx) {
                        return none
                    }
                    win_sid := cells.bt.CellLoadShapeId(cells.c, win_idx, cage.ObjectHeaderBytes)
                    win_rec := env.ss.GetShape(win_sid)
                    if !win_rec.IsValid() || win_rec.instance_type == exotic.InstanceWindowProxy {
                        return none
                    }
                    if !env.realm.CheckSubspaceAccess(win_rec.realm_subspace, word.EncodeObjectUnchecked(obj), win_val) {
                        return none
                    }
                    out_val = win_val
                } else if srec.instance_type == exotic.InstanceSharedStruct {
                    if (srec.flags & (shape.ShapeFlagDictionary | shape.ShapeFlagExoticGet | shape.ShapeFlagUnstable)) != 0 {
                        return none
                    }
                    if byte_off < cage.ObjectHeaderBytes +% (u64(exotic.SharedStructFixedWords) << 3) {
                        return none
                    }
                    r := cells.c.LoadAlignedWordRelaxed(obj, cell_size, byte_off)
                    if !r.ok {
                        return none
                    }
                    if word.IsReference(r.val) {
                        // acquire; pairs with the release in PublishPrimitiveRef (A9)
                        atomic.Fence(atomic.Acquire)
                    }
                    out_val = r.val
                } else {
                    if !IsPlainIcShape(&srec) {
                        return none
                    }
                    // Guard unmaterialized lazy closure `.prototype` slots: miss so slow path materializes.
                    if srec.instance_type == cell.InstanceFunction &&
                        byte_off == cell.InlineSlotOffset(u32(srec.internal_words), 2) &&
                        cells.bt.CellLoadRef32(cells.c, obj, closure.OffCaptureCount, closure.OffFunctionIndex +% 4) != 0 {
                        return none
                    }
                    out_val = cells.bt.CellLoadValue(cells.c, obj, cell_size, byte_off)
                }
            }
            .LoadElems {
                if argc != 1 {
                    return none
                }
                obj := Trunc[u32](args[0])
                cells := env.s.Cells()
                if !HasValidObjectHeader(cells.bt, obj) || cells.bt.CheckCellAccess(obj, cage.OffElements, 4, cage.ObjectHeaderBytes) != cage.Hv4Status.Ok {
                    return none
                }
                srec := env.ss.GetShape(cells.bt.CellLoadShapeId(cells.c, obj, cage.ObjectHeaderBytes))
                if !srec.IsValid() || !IsPlainIcShape(&srec) {
                    return none
                }
                elems_idx := cells.bt.CellLoadRef32(cells.c, obj, cage.ObjectHeaderBytes, cage.OffElements)
                out_val = u64(elems_idx)
                owner_obj = obj
            }
            .LoadLength {
                if argc != 1 {
                    return none
                }
                elems_idx := Trunc[u32](args[0])
                if elems_idx == 0 {
                    out_val = 0
                } else {
                    cells := env.s.Cells()
                    if cells.bt.CheckCellAccess(elems_idx, elements.OffStoreLength, 4, elements.StoreHeaderBytes) != cage.Hv4Status.Ok {
                        return none
                    }
                    out_val = u64(cells.bt.CellLoadRef32(cells.c, elems_idx, elements.StoreHeaderBytes, elements.OffStoreLength))
                }
            }
            .LoadElem {
                if argc != 2 {
                    return none
                }
                arg0_b := table.OpByte(pos -% Trunc[u32](argc))
                if (arg0_b & WireTagMask) != WireTagReg {
                    return none
                }
                r0 := Cast[int](arg0_b & WireIndexMask)
                if r0 >= MaxStubRegs || reg_owners[r0] == 0 {
                    return none
                }
                obj := reg_owners[r0]
                var h := runtime.HeapOf(mut *env.s)
                got := elements.GetElement(&h, obj, Trunc[u32](args[1])) else {
                    return none
                }
                out_val = got
            }
            .StoreSlot {
                if argc != 3 {
                    return none
                }
                if !ExecStoreSlotRaw(env, Trunc[u32](args[0]), args[1], args[2]) {
                    return none
                }
                out_val = args[2]
            }
            .StoreElem {
                if argc != 3 {
                    return none
                }
                arg0_b := table.OpByte(pos -% Trunc[u32](argc))
                if (arg0_b & WireTagMask) != WireTagReg {
                    return none
                }
                r0 := Cast[int](arg0_b & WireIndexMask)
                if r0 >= MaxStubRegs || reg_owners[r0] == 0 {
                    return none
                }
                obj := reg_owners[r0]
                if !ExecStoreElemRaw(env, obj, Trunc[u32](args[1]), args[2]) {
                    return none
                }
                out_val = args[2]
            }
            .TrueVal {
                out_val = word.True
            }
            .FalseVal {
                out_val = word.False
            }
            .Undefined {
                out_val = word.Undefined
            }
            .Null {
                out_val = word.Null
            }
            .MovVal {
                if argc != 1 {
                    return none
                }
                out_val = args[0]
            }
            .ReturnVal {
                if argc != 1 {
                    return none
                }
                return some(word.Value(args[0]))
            }
            _ {
                return none
            }
        }
        if dst != NoStubReg {
            d := Cast[int](dst)
            regs[d] = out_val
            reg_owners[d] = owner_obj
        }
    }
    return none
}

/// Walks up to `MaxChainStubs` stubs in `(table, head)` and executes the first stub whose guards pass, returning
/// `none` on miss, empty chain, or megamorphic site (CT7.4, CT7.7).
export RunIcChain(
    env: mut runtime.Env,
    table: &ic.StubTable,
    head: &atomic.Atomic[u32],
    operands: []word.Value,
): ?word.Value {
    var cur := ic.LoadHead(head)
    var hops: u32 = 0
    for ic.IsStubIndex(cur) && hops < MaxChainStubs {
        rec := table.Record(cur)
        if res := ExecIcStub(env, table, &rec, operands) {
            return some(res)
        }
        cur = rec.next
        hops += 1
    }
    return none
}
