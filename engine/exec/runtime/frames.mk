// Why: Ray, native functions, and JIT adapters share a single VM-stack call frame
// layout, prologue expansion, realm save/restore, and overflow commit protocol.
// What: CallFrame, PushFrame, Prologue, PopFrame, GrowVmStack, and GrowVmStackForEntry.
// How: PushFrame writes an args-only frame saving caller fp in cell 0 and realm in cell 4,
// Prologue moves overflow arguments and zero/undefined-fills registers, and PopFrame restores.

import oct_heap.cx
import oct_heap.roots
import oct_heap.stack
import oct_heap.word
import std.build
import tuning

/// What a default-form caller knows about a call: the callee's function index with its A and R (from its function
/// entry, CT8.1), the argument count, the return state (cell 2: a Ray caller's call-instruction offset, or 0 for a
/// Mk-native caller, for which PushFrame writes `cx.lumen_pc`), the callee, `new_target`, `this`, and the callee
/// function's realm, which becomes `cx.realm` (CT12.1).
export struct CallFrame {
    export fn_index: u32
    export arity: u16
    export regs: u16
    export argc: u32
    export return_state: u64
    export callee: word.Value
    export new_target: word.Value
    export this: word.Value
    export realm: uint
}

/// Pushes `f`'s callee frame args-only, its full frame `8 * (8 + R + max(argc, A))` reserved under `vm_limit`
/// (03 4.1.2 steps 2 and 3): checks the JS depth against `js_depth_limit` (CT1.6, CT1.7), commits the VM stack's
/// next block when the frame does not fit (GrowVmStack), then writes cells 0 to 7, sets `vm_sp` past the frame,
/// `lumen_fp` to it and `cx.realm` to the callee's, and counts the depth. The frame's base is `cx.vm_sp` before
/// the call; the caller then writes argument i into cell 8 + i before any safepoint, since the args-only frame's
/// scan range already covers those cells (CT1.1). Returns Undefined, or EXC with a RangeError pending and nothing
/// pushed.
///
/// Cell 2 is the pc of the frame below: a Ray caller's call offset as it passes it, or, for a Mk-native
/// push (`return_state` 0: a builtin's call, the runtime's calls through the Ray slot, a script's body, the runtime
/// scope frame), `cx.lumen_pc`, the innermost Ray frame's suspended pc, so a stack walk finds it there once the
/// pushed frame runs. Every Mk-native push goes through here (K4). A Lumen caller whose call sits at offset 0 passes
/// 0 too, which is sound: its Call arm stored that pc in `cx.lumen_pc` before leaving the loop.
export PushFrame(h: mut roots.Heap, vs: mut stack.VmStack, f: &CallFrame): word.Value {
    if h.Cx().js_depth >= h.Cx().js_depth_limit {
        return ThrowRangeError(mut *h, "Maximum call stack size exceeded")
    }
    fp := h.Cx().vm_sp
    bytes := stack.LumenFrameBytes(f.arity, f.regs, u64(f.argc))
    if bytes > Room(h.Cx(), fp) {
        if word.IsSentinel(GrowVmStack(mut *h, vs, fp, bytes)) {
            return word.Exc
        }
    }
    c := h.CxMut()
    WriteCalleeFrame(c, vs, fp, bytes, f)
    c.js_depth = c.js_depth +% 1
    return word.Undefined
}

// Writes the reserved args-only frame. The caller owns the JS depth protocol.
WriteCalleeFrame(c: mut cx.Cx, vs: mut stack.VmStack, fp: u64, bytes: u64, f: &CallFrame) {
    vs.WriteFrameHeader(fp, stack.LumenFrameHeader(
        caller_vm_sp: c.lumen_fp,
        code_cell: stack.EncodeLumenCodeCell(f.fn_index, true),
        return_state: if f.return_state != 0 { f.return_state } else { u64(c.lumen_pc) },
        argc: u64(f.argc),
        caller_realm: u64(c.realm),
    ))
    vs.WriteFrameCell(fp, stack.CellCallee, f.callee)
    vs.WriteFrameCell(fp, stack.CellNewTarget, f.new_target)
    vs.WriteFrameCell(fp, stack.CellThis, f.this)
    c.vm_sp = fp +% bytes
    c.lumen_fp = fp
    c.realm = f.realm
}

/// The callee's prologue (03 4.1.2 step 3; CT1, LB1): moves the arguments past A, cells 8+A to 7+argc, to the
/// overflow area above the R registers, fills the missing declared arguments and all R registers with Undefined,
/// and only then clears the args-only bit, so every cell of CT1.1's scan range holds a value word before the first
/// safepoint.
export Prologue(vs: mut stack.VmStack, fp: u64, arity: u16, regs: u16, argc: u32) {
    a := u64(arity)
    r := u64(regs)
    n := u64(argc)
    // Overflow move, top down: the areas overlap when argc - A > R. With no registers every argument stays put.
    if r > 0 {
        var i := n
        for i > a {
            i -= 1
            vs.WriteFrameCell(fp, stack.CellArgsBase +% r +% i, vs.ReadFrameCell(fp, stack.CellArgsBase +% i))
        }
    }
    // Missing declared arguments.
    for k in n..a {
        vs.WriteFrameCell(fp, stack.CellArgsBase +% k, word.Undefined)
    }
    // The R registers (LB1).
    regs_at := stack.CellArgsBase +% a
    for cell in regs_at..regs_at +% r {
        vs.WriteFrameCell(fp, cell, word.Undefined)
    }
    if build.Profile != build.ProfileKind.Release {
        CheckFill(&*vs, fp, regs_at, r, n)
    }
    vs.ClearFrameArgsOnly(fp)
}

// Checked-build assertion: the prologue ran for the argc its caller pushed, and the fill left every
// one of the R cells from `regs_at` holding Undefined, read back after the overflow move that shares those cells.
CheckFill(vs: &stack.VmStack, fp: u64, regs_at: u64, r: u64, argc: u64) {
    // INVARIANT LB1: PushFrame wrote cell 3 from the same CallFrame whose argc the prologue was given.
    Assert(vs.ReadFrameCell(fp, stack.CellArgc) == argc)
    for cell in regs_at..regs_at +% r {
        // INVARIANT LB1: the fill above wrote Undefined to each register cell, after the move that may read them.
        Assert(vs.ReadFrameCell(fp, cell) == word.Undefined)
    }
}

/// Pops the frame at `fp` (03 4.1.2's return; CT12.5): `vm_sp` back to `fp`, `cx.realm` from its caller-realm
/// cell, `lumen_fp` from cell 0, and the depth uncounted. Returns the previous frame's base.
export PopFrame(c: mut cx.Cx, vs: &stack.VmStack, fp: u64): u64 {
    prev := vs.ReadFrameCell(fp, stack.CellCallerVmSp)
    c.realm = Trunc[uint](vs.ReadFrameCell(fp, stack.CellCallerRealm))
    c.vm_sp = fp
    c.lumen_fp = prev
    c.js_depth = c.js_depth -% 1
    return prev
}

// The bytes between `fp` and `vm_limit`.
Room(c: &cx.Cx, fp: u64): u64 {
    return if c.vm_limit > fp { c.vm_limit - fp } else { 0 }
}

/// The one function every tier's failed frame-push check calls: commits the VM stack's next blocks
/// until a frame of `bytes` at `fp` fits under `vm_limit`, raising `vm_limit`; throws a RangeError, and returns EXC,
/// only when the reservation's end is reached. Returns Undefined when the frame fits.
export GrowVmStack(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, bytes: u64): word.Value {
    // A frame past the reservation's usable end can never fit: throw without committing the rest of it.
    usable := vs.ReserveBytes() -% tuning.VmLimitReserveBytes
    if fp > usable || bytes > usable - fp {
        return ThrowRangeError(mut *h, "Maximum call stack size exceeded")
    }
    for bytes > Room(h.Cx(), fp) {
        _ = vs.CommitNextBlock(tuning.VmCommitBlockBytes) else {
            return ThrowRangeError(mut *h, "Maximum call stack size exceeded")
        }
        h.CxMut().vm_limit = vs.VmLimit(tuning.VmLimitReserveBytes)
    }
    return word.Undefined
}

/// Grows the VM stack to the absolute offset passed by compiled code's FramePush (CT1.7).
/// Returns zero on success or EXC with the current realm's RangeError pending on reservation exhaustion.
export GrowVmStackForEntry(env: mut Env, needed: u64): word.Value {
    sp := env.s.agent_cx.vm_sp
    if needed < sp {
        return ThrowIn(env, ErrorKind.Internal, "")
    }
    var h := roots.Heap.New(mut *env.s.agent_cx, env.pk) else {
        return ThrowIn(env, ErrorKind.Internal, "")
    }
    r := GrowVmStack(mut h, mut *env.vs, sp, needed - sp)
    if r == word.Exc {
        return ThrowIn(env, ErrorKind.RangeError, "Maximum call stack size exceeded")
    }
    return if r == word.Term { r } else { 0 }
}
