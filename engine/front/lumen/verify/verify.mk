// Why: trusted bytecode execution requires a reusable, panic-free verifier gating publication of every
// compiled or cached function image.
//
// What: Layer, Rule, RuleId, Rejection, Rejected, VerifyError, Limits, ChildCaptures, Verifier,
// Verify, and VerifyAndPublish.
//
// How: orchestrates header/structural checks, table checks, and flow checks over one reusable Verifier
// buffer set and gates the trusted FnStateTable verified bit behind VerifyCap.

import lumen
import lumen.rows
import oct_heap.trusted
import spectrum.sem

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + lumen.Layer() + rows.Layer() + trusted.Layer()
}

/// The verifier rule a rejected code record broke (LV1 to LV16).
export enum Rule {
    /// LV1: header bounds; every count and offset inside the record; the frame cap.
    HeaderBounds
    /// LV2: decoding; known opcodes, no double prefix, no truncated operand, no fall-through at the end.
    Decoding
    /// LV3: every jump, switch-table and handler target is an instruction start.
    JumpTargets
    /// LV4: registers and register runs inside the frame; register 0 written only by BindThis and CoerceThis.
    Registers
    /// LV5: every constant index inside the pool and of the kind its operand row requires; a
    /// function or switch-table constant named by one instruction only.
    Constants
    /// LV6: every feedback slot inside the slot array, of its opcode's kind, used by one instruction.
    Slots
    /// LV7: intrinsic, capture, runtime-function, message, module-variable and suspend indexes inside their tables.
    TableIndexes
    /// LV8: each opcode only in the function kinds and flags that may contain it.
    FunctionKind
    /// LV9: operand shapes beyond the encoding, such as the three-register `rec` runs of iteration.
    OperandTypes
    /// LV10: exception ranges on instruction starts, properly nested, handlers starting with GetPending.
    ExceptionTable
    /// LV11: suspend table: one ordered row per Yield/Await, valid resume PC, GenResumeMode after Yield, R-bit bitmaps.
    SuspendTable
    /// LV12: a nested function's capture descriptors name places of this record.
    Captures
    /// LV13: the only backward jump is Loop, and each Loop's target dominates it.
    BackEdges
    /// LV14: no register that may hold the hole is read by an unchecked opcode.
    Tdz
    /// LV15: the position and name tables name instruction starts and declared places.
    SideTables
    /// LV16: quickened and debug bytecode copies differ only in valid opcode bytes after prefixes with matching Break side table.
    DebugCopy
}

/// Returns the design id of `rule` (`LV1` to `LV16`) for diagnostics.
export RuleId(rule: Rule): str {
    return match rule {
        Rule.HeaderBounds { "LV1" }
        Rule.Decoding { "LV2" }
        Rule.JumpTargets { "LV3" }
        Rule.Registers { "LV4" }
        Rule.Constants { "LV5" }
        Rule.Slots { "LV6" }
        Rule.TableIndexes { "LV7" }
        Rule.FunctionKind { "LV8" }
        Rule.OperandTypes { "LV9" }
        Rule.ExceptionTable { "LV10" }
        Rule.SuspendTable { "LV11" }
        Rule.Captures { "LV12" }
        Rule.BackEdges { "LV13" }
        Rule.Tdz { "LV14" }
        Rule.SideTables { "LV15" }
        Rule.DebugCopy { "LV16" }
    }
}

/// Why the last verified record was rejected: the rule and the bytecode offset it names
/// (the instruction, handler entry or table row; 0 for a header rule).
export struct Rejection {
    /// The broken rule.
    export rule: Rule
    /// The offending bytecode offset.
    export pc: u32
}

/// The record broke a rule; `Verifier.LastRejection` names it.
export error Rejected

/// Result of verification: a rejection, or the arena ran out while sizing scratch buffers.
export type VerifyError = Rejected | OutOfMemory

/// Sizes of the tables outside the code record that LV7 bounds indexes against. The caller
/// supplies them: the realm's intrinsic count, the runtime-function table, the message
/// table and the module's variable count (0 outside a module).
export struct Limits {
    /// Number of realm intrinsics an `Intrinsic` operand may name.
    export intrinsics: u32
    /// Number of runtime functions `CallRuntime` may name.
    export runtime_fns: u32
    /// Number of message ids the `Throw*` family may name.
    export messages: u32
    /// Number of module variables `LdModuleVar` and `StModuleVar` may name.
    export module_vars: u32
}

/// Where the verifier finds the capture descriptors of the nested functions a record creates
/// (LV12, LV14). Function state records or a lazy body's resolved row answer it.
export interface ChildCaptures {
    /// The capture descriptors of the function `fn_index` names, or none when it names no function.
    Captures(&self, fn_index: u32): ?[]lumen.CaptureDesc from self
}

// A jump or switch-table target inside the code whose direction LV13 allowed, waiting for the
// instruction-start bitmap that LV3 checks it against once every instruction is decoded.
struct PendingTarget {
    from_pc: u32
    to: u32
}

// A CreateClosure or CreateClass site and the function it names (LV12, LV14).
struct ClosureSite {
    pc: u32
    fn_index: u32
}

// One Yield or Await instruction observed during ScanCode, checked against `rec.suspends` (LV11).
struct SeenSuspend {
    pc: u32
    next_pc: u32
    index: u32
    is_yield: bool
}

/// Verifies Lumen code records. One Verifier serves many records: every
/// scratch buffer is reset, not reallocated, per record, so verification allocates only when a
/// record is larger than every earlier one.
export view struct Verifier {
    rejection: Rejection
    // Per record: the exclusive register bound 1 + A + R (LV4), the record's function-kind bit
    // and its strict flag (LV8), set by ResetScan.
    frame: i64
    kind_bit: sem.FnKindMask
    strict: bool
    starts: List[u64]
    leaders: List[u64]
    slot_used: List[u64]
    const_used: List[u64]
    targets: List[PendingTarget]
    sites: List[ClosureSite]
    site_reads: List[u32]
    site_read_end: List[u32]
    handler_order: List[HandlerKey]
    open: List[HandlerKey]
    seen_suspends: List[SeenSuspend]
    has_loop: bool
    tdz: TdzMap
    cells: CellMap
    cfg: Cfg
    dom: DomTree
    flow: TdzFlow
}

/// Creates a verifier whose scratch buffers live in `a`.
export Verifier.New(a: &Arena): Verifier {
    return Verifier(
        rejection: Rejection(rule: Rule.HeaderBounds, pc: 0),
        frame: 0,
        kind_bit: 0,
        strict: false,
        starts: List[u64].New(a),
        leaders: List[u64].New(a),
        slot_used: List[u64].New(a),
        const_used: List[u64].New(a),
        targets: List[PendingTarget].New(a),
        sites: List[ClosureSite].New(a),
        site_reads: List[u32].New(a),
        site_read_end: List[u32].New(a),
        handler_order: List[HandlerKey].New(a),
        open: List[HandlerKey].New(a),
        seen_suspends: List[SeenSuspend].New(a),
        has_loop: false,
        tdz: TdzMap.New(a),
        cells: CellMap.New(a),
        cfg: Cfg.New(a),
        dom: DomTree.New(a),
        flow: TdzFlow.New(a),
    )
}

/// The rule and offset of the last rejection.
export Verifier.LastRejection(&self): Rejection {
    return self.rejection
}

// Records the rejection and fails with Rejected.
Verifier.Reject(mut self, rule: Rule, pc: u32): Rejected!void {
    self.rejection = Rejection(rule: rule, pc: pc)
    fail Rejected
}

/// Checks `rec` against LV1 to LV10 and LV12 to LV15 before its first
/// execution. `limits` bounds the indexes into tables outside the record; `children` gives the
/// capture descriptors of the functions it creates. On Rejected, `v.LastRejection()` names the
/// rule. The structural rules cost one linear pass over the code and one over each table; LV13's
/// dominator pass runs only when the record has a Loop, and LV14's dataflow only when it has a
/// TDZ register. Allocates only to grow `v`'s buffers past their largest earlier size.
export Verify[C: ChildCaptures](v: mut Verifier, rec: &lumen.CodeRecord, limits: &Limits, children: &C): VerifyError!void {
    try v.CheckHeader(rec)
    try v.ScanCode(rec, limits)
    try v.CheckTargets()
    try v.CheckHandlers(rec)
    try v.CheckSuspends(rec)
    for i in 0..v.sites.Len() {
        site := v.sites.Items()[i]
        caps := children.Captures(site.fn_index) else {
            try v.Reject(Rule.Captures, site.pc)
            return
        }
        try v.CheckChildCaptures(rec, site.pc, caps)
    }
    try v.CheckSideTables(rec)
    try v.CheckFlow(rec)
}

/// Verifies function `fn_index`'s trusted image and, if it passes, sets the verified bit of its
/// function state record: the one place the verified bit is set. `cap` is `states`' own
/// VerifyCap, which the root hands to this function alone, so no other holder of the table sets a
/// bit or reads an unverified image. It decodes the very bytes the record names (lumen.ReadImage,
/// into `a`), runs Verify over them, and sets the bit only if the record still names that image,
/// which is never freed or reused while its table lives. So the bit means Verify passed over those
/// exact bytes, and since it takes an index, not a record, verifying another record cannot bless
/// this one. Rejected under LV1 (pc 0) when `cap` is another table's, the index has no image (no
/// live record, or a body not built yet), the image does not decode, or the function was freed
/// meanwhile; otherwise as Verify.
export VerifyAndPublish[C: ChildCaptures](
    v: mut Verifier,
    a: &Arena,
    cap: &trusted.VerifyCap,
    states: &trusted.FnStateTable,
    fn_index: u32,
    limits: &Limits,
    children: &C,
): VerifyError!void {
    image := cap.Image(states, fn_index) else {
        try v.Reject(Rule.HeaderBounds, 0)
        return
    }
    rec := lumen.ReadImage(a, image.Bytes()) else err {
        match err {
            OutOfMemory { fail OutOfMemory }
            _ {
                try v.Reject(Rule.HeaderBounds, 0)
                return
            }
        }
    }
    try Verify(v, &rec, limits, children)
    if !cap.SetVerified(states, fn_index, image.Ref()) {
        try v.Reject(Rule.HeaderBounds, 0)
    }
}
