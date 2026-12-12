// Why: Resolves `Op.Break` hits against per-agent breakpoint/step tables, shared debug copies, and C-frame nesting depth.
// What: `BreakActionKind`, `BreakResolution`, `ResolveDebugBreak`, `ResolveDispatchOpcode`, and `CheckDeferredBreakAtPoll`.
// How: Returns `PassThrough` when another agent owns the breakpoint, `DeferCFrame` when `c_frame_depth > 0`, or `Pause` with the side-table opcode for single-stepping.

import oct_front.lumen
import oct_front.spectrum.ops
import oct_heap.cx
import runtime

/// Action chosen by `ResolveDebugBreak` for the running agent at `(fn_index, pc)`.
export enum BreakActionKind {
    /// Running agent has no breakpoint or step here; dispatch `orig_opcode` transparently.
    PassThrough
    /// Running agent hit its own breakpoint/step with no live C frame; pause before stepping `orig_opcode`.
    Pause
    /// Running agent hit its own breakpoint/step under a live C frame; record deferred hit and continue.
    DeferCFrame
    /// Frame has no matching side-table entry at `pc` (corrupt/untracked `Op.Break`).
    InternalError
}

/// Resolution result returned by `ResolveDebugBreak`.
export struct BreakResolution {
    /// Whether to pass through, pause now, defer across a live C frame, or fail internally.
    export action: BreakActionKind
    /// Side-table opcode byte replaced by `Op.Break` (base `0x00..0xBF` or quickened `0xC0..0xFD`).
    export orig_opcode: u8
    /// True iff `agent` matched an active single-step target at `(fn_index, pc)`.
    export is_step: bool
    /// True iff `orig_opcode` is a quickened bytecode opcode (`0xC0..0xFD`).
    export is_quickened: bool
    /// True iff `agent` owns an explicit breakpoint at `(fn_index, pc)`.
    export is_breakpoint: bool
}

/// Resolves an `Op.Break` trap at `(fn_index, pc)` in `agent` against `cluster`'s `DebugCopy` side table
/// .
export ResolveDebugBreak(
    cluster: &runtime.ClusterDebugState,
    agent: mut runtime.AgentDebugState,
    cx_ref: mut cx.Cx,
    fn_index: u32,
    pc: u32,
): BreakResolution {
    entry := cluster.LookupOpcode(fn_index, pc) else {
        return BreakResolution(
            action: BreakActionKind.InternalError,
            orig_opcode: 0xFF,
            is_step: false,
            is_quickened: false,
            is_breakpoint: false,
        )
    }
    cx_ref.lumen_pc = pc
    raw_bp := agent.HasBreakpoint(fn_index, pc)
    // OCT: intentional:
    // `Debugger.setBreakpointsActive(false)` gates only breakpoints the client set, while a source `debugger;`
    // statement still pauses. This deviates from V8, whose deactivation also skips `debugger;`. The statement's site is
    // patched like a breakpoint, so its original opcode is what tells it apart here.
    has_bp := raw_bp && (agent.BreakpointsActive() || entry.orig_opcode == ops.OpCode(ops.Op.Debugger))
    has_step := agent.HasStepAt(fn_index, pc)
    is_q := runtime.IsQuickenedOpcode(entry.orig_opcode)
    if !has_bp && !has_step {
        return BreakResolution(
            action: BreakActionKind.PassThrough,
            orig_opcode: entry.orig_opcode,
            is_step: false,
            is_quickened: is_q,
            is_breakpoint: false,
        )
    }
    if has_step {
        agent.ClearStepTarget()
    }
    if agent.InCFrame() {
        agent.RecordDeferredHit(runtime.BreakHit(
            fn_index: fn_index,
            pc: pc,
            orig_opcode: entry.orig_opcode,
            deferred: true,
        ))
        return BreakResolution(
            action: BreakActionKind.DeferCFrame,
            orig_opcode: entry.orig_opcode,
            is_step: has_step,
            is_quickened: is_q,
            is_breakpoint: has_bp,
        )
    }
    return BreakResolution(
        action: BreakActionKind.Pause,
        orig_opcode: entry.orig_opcode,
        is_step: has_step,
        is_quickened: is_q,
        is_breakpoint: has_bp,
    )
}

/// Resolves the base opcode byte (`0x00..0xBF`) for executing one instruction at `pc` inside Ray's
/// frame loop. When `orig_opcode` is quickened (`0xC0..0xFD`), falls back
/// to the verified unquickened `base_code`'s opcode byte at the same offset (preserving width/operands).
export ResolveDispatchOpcode(base_code: []u8, orig_opcode: u8, pc: u32): ?u8 {
    if orig_opcode <= lumen.BaseOpcodeMax {
        return some(orig_opcode)
    }
    if !runtime.IsQuickenedOpcode(orig_opcode) {
        return none
    }
    op_off := runtime.OpcodeOffsetAt(base_code, pc) else {
        return none
    }
    base_op := base_code[Cast[int](op_off)]
    if base_op > lumen.BaseOpcodeMax {
        return none
    }
    return some(base_op)
}

/// Checks at an entry or loop poll whether `agent` has a deferred C-frame breakpoint hit that is now
/// ready to pause because no C frame remains on the stack.
export CheckDeferredBreakAtPoll(agent: mut runtime.AgentDebugState): ?runtime.BreakHit {
    return agent.TakeDeferredHitIfReady()
}
