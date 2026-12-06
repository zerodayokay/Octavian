// Why: Evaluates Helios O1/O2 inlining eligibility for call sites and candidate callees in O(1) time.
// What: `InlineLimits`, `InlineLimitsO1`, `InlineLimitsO2`, `InlineRefusal`, `FunctionShapeId`, `NoFunctionShape`, `VerifiedFunctionShape`, `InlineCallee`, `InlineCallees`, `InlineCaller`, `InlineSiteCheck`, and `InlineCalleeCheck`.
// How: Checks call-target counts (1 for O1, up to 4 for O2), ledger guard prohibitions, callee feedback/eval/`with`/frame-kind eligibility, one-level self-recursion caps, depth/byte/ratio budgets, and verified `InstanceFunction` closure shape tokens.

import helios_ir
import oct_front.lumen
import oct_object.shape
import tuning

/// Inlining budget thresholds for a compilation tier.
export struct InlineLimits {
    /// The most bytecode bytes of one callee.
    export callee_bytes: u32
    /// The deepest inlined frame (the compiled function is depth 0).
    export depth: u8
    /// The total inlined bytecode is at most this times the compiled function's.
    export ratio: u32
    /// The most inlined bytecode bytes in one compile.
    export total_bytes: u32
    /// The most call targets an inlined site may name (1: monomorphic only).
    export targets: u8
}

/// Helios O1 inlining limits.
export InlineLimitsO1(): InlineLimits {
    return InlineLimits(
        callee_bytes: tuning.InlineO1CalleeBytes,
        depth: tuning.InlineO1Depth,
        ratio: tuning.InlineO1TotalRatio,
        total_bytes: tuning.InlineO1TotalBytes,
        targets: tuning.InlineO1Targets,
    )
}

/// Helios O2 inlining limits, including polymorphic call sites.
export InlineLimitsO2(): InlineLimits {
    return InlineLimits(
        callee_bytes: tuning.InlineO2CalleeBytes,
        depth: tuning.InlineO2Depth,
        ratio: tuning.InlineO2TotalRatio,
        total_bytes: tuning.InlineO2TotalBytes,
        targets: tuning.InlineO2Targets,
    )
}

/// Why a site was not inlined (`Inlined` when it was).
export enum InlineRefusal {
    /// Every condition held.
    Inlined
    /// The site's feedback names no call target, too many, or more than the limits inline.
    Targets
    /// The ledger holds a kind of a guard the inline needs (`Function`, `SameRealm`, `IcMiss`).
    Ledger
    /// The target has no bytecode code record (a builtin, host, bound or proxy function).
    NoCallee
    /// The callee's code record has no feedback yet.
    NoFeedback
    /// The callee is of a kind whose call does more than run its bytecode (see `InlineCalleeCheck`).
    Kind
    /// The callee contains a direct `eval`.
    DirectEval
    /// The callee uses `with` (a dynamic environment).
    With
    /// The callee needs what an inlined frame cannot give yet (see `InlineCalleeCheck`).
    Unsupported
    /// The callee is the caller, past one level of self-recursion.
    Recursion
    /// The callee would be deeper than the limits allow.
    Depth
    /// The callee's bytecode is longer than the limits allow.
    CalleeSize
    /// The total inlined bytecode would pass the ratio to the compiled function's.
    TotalRatio
    /// The total inlined bytecode would pass the byte limit.
    TotalBytes
}

/// Shape id verified against `ShapeSpace` to be a valid `InstanceFunction` closure shape.
/// Its field is private so external callers must obtain nonzero tokens through `VerifiedFunctionShape`.
export struct FunctionShapeId {
    raw: u32
}

/// Sentinel representing an unverified or absent closure shape (refused by polymorphic inlining).
export const NoFunctionShape: FunctionShapeId = FunctionShapeId(raw: 0)

/// Validates `shape_id` in `ss`: returns a `FunctionShapeId` iff `shape_id != 0` and `ss.GetShape(shape_id)` is a
/// valid `shape.InstanceFunction` shape, else `NoFunctionShape`.
export VerifiedFunctionShape(ss: &shape.ShapeSpace, shape_id: u32): FunctionShapeId {
    if shape_id == 0 {
        return NoFunctionShape
    }
    rec := ss.GetShape(shape_id)
    if !rec.IsValid() || rec.instance_type != shape.InstanceFunction {
        return NoFunctionShape
    }
    return FunctionShapeId(raw: shape_id)
}

/// Returns the underlying verified shape id, or `0` for `NoFunctionShape`.
export FunctionShapeId.Raw(&self): u32 {
    return self.raw
}

/// What the inliner knows of one call target (populated from the code table or supplied in tests).
export view struct InlineCallee {
    /// The callee's code record and its feedback, the input of its build.
    export input: CompileInput
    /// True when the callee's feedback table exists (it has run).
    export has_feedback: bool
    /// True when the callee has a rest parameter (its bytecode has `CreateRest`).
    export rest: bool
    /// The callee's `no-debug` cell in the cluster's table, which joins the compile's `deps` when
    /// it is inlined, or `BuildNoCell`.
    export no_debug: u32
    /// Verified `InstanceFunction` closure shape id for shape-guarded polymorphic dispatch;
    /// `NoFunctionShape` when unknown (polymorphic sites remain generic unless every arm supplies a verified function shape).
    export closure_shape: FunctionShapeId
}

/// Lookup interface for call target descriptors by function index.
export interface InlineCallees {
    /// The target with function index `fn_index`, or none when it has no bytecode code record.
    Callee(&self, fn_index: u32): ?InlineCallee from self
}

/// The frame a call site is in, as the policy reads it.
export struct InlineCaller {
    /// Its inlining depth (0 for the compiled function).
    export depth: u8
    /// Its function index.
    export fn_index: u32
    /// How many frames of self-recursion end in it (the compiled function and a non-recursive callee: 0).
    export self_level: u8
    /// The compiled function's bytecode bytes.
    export root_bytes: u32
    /// The bytecode bytes already inlined in this compile.
    export total: u32
}

/// Checks site-level inlining eligibility for a call site with profile `prof` and recorded ledger word `ledger`.
export InlineSiteCheck(limits: &InlineLimits, prof: &SiteProfile, ledger: u32): InlineRefusal {
    n := prof.ntargets
    if n == 0 || n == BuildMegamorphic || n > limits.targets || int(n) > prof.targets.Len() {
        return InlineRefusal.Targets
    }
    var held := BuildLedgerBit(helios_ir.CheckKind.Function) | BuildLedgerBit(helios_ir.CheckKind.SameRealm)
    if n > 1 {
        held = held | BuildLedgerBit(helios_ir.CheckKind.IcMiss)
    }
    if (ledger & held) != 0 {
        return InlineRefusal.Ledger
    }
    return InlineRefusal.Inlined
}

/// Checks callee-level inlining eligibility for target `fn_index` (`c` its record; a target with none is `NoCallee`) called with
/// `argc` arguments from `caller`, when `pending` bytes are already inlined at this site (a polymorphic site's
/// earlier arms).
///
/// OCT: a callee whose `[[Call]]` does more than run its bytecode in a
/// fresh frame (a class constructor throws, a generator or async function makes its object or promise and suspends,
/// a script, module, eval, field initializer or static block is never a call target) is not inlined.
///
/// OCT: three additional refusals until inlined frames support them:
/// a rest parameter (the rest array's lowering), a mapped `arguments` object (it aliases the parameters' registers,
/// which SSA values cannot), and an `arguments` object with more arguments than parameters (a frame state has no
/// slot for the overflow arguments, so an exit before the object is made could not rebuild them).
export InlineCalleeCheck(limits: &InlineLimits, caller: &InlineCaller, fn_index: u32, c: &InlineCallee, argc: u32, pending: u32): InlineRefusal {
    if !c.has_feedback {
        return InlineRefusal.NoFeedback
    }
    rec := c.input.rec
    if !InlKindInlinable(rec.kind) {
        return InlineRefusal.Kind
    }
    if (rec.flags & lumen.FlagHasDirectEval) != 0 {
        return InlineRefusal.DirectEval
    }
    if (rec.flags & lumen.FlagUsesDynEnv) != 0 {
        return InlineRefusal.With
    }
    args := rec.flags & lumen.FlagArgsMask
    if c.rest || (args & lumen.FlagArgsMapped) != 0 || (args != 0 && argc > u32(rec.param_count)) {
        return InlineRefusal.Unsupported
    }
    if fn_index == caller.fn_index && caller.self_level >= 1 {
        return InlineRefusal.Recursion
    }
    if u32(caller.depth) + 1 > u32(limits.depth) {
        return InlineRefusal.Depth
    }
    bytes := Trunc[u64](rec.code.Len())
    if bytes > u64(limits.callee_bytes) {
        return InlineRefusal.CalleeSize
    }
    total := u64(caller.total) + u64(pending) + bytes
    if total > u64(limits.ratio) * u64(caller.root_bytes) {
        return InlineRefusal.TotalRatio
    }
    if total > u64(limits.total_bytes) {
        return InlineRefusal.TotalBytes
    }
    return InlineRefusal.Inlined
}

// True for the function kinds an inlined frame stands for exactly: a call of them runs their bytecode in a fresh
// frame and nothing else (ECMA-262 10.2.1 [[Call]] of an ordinary non-constructor, arrow or method function).
InlKindInlinable(k: lumen.FunctionKind): bool {
    return match k {
        .Normal | .Arrow | .Method | .Getter | .Setter { true }
        _ { false }
    }
}
