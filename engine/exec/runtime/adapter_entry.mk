// Why: JIT-generated frames enter Ray or Mk native functions through an adapter prologue
// that has already pushed an args-only frame and incremented call depth.
// What: AdapterRunRay and AdapterCallNative.
// How: validates the prepared LumenFrameHeader via AdpFrame and dispatches either through
// Env.ray or the registered NativeFn while keeping native stack ownership intact.

import oct_front.lumen
import oct_heap.cx
import oct_heap.stack
import oct_heap.trusted
import oct_heap.cage
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.shape

// The generated caller pushed and published an args-only frame. The adapter prologue has counted its depth.
AdpFrame(env: &Env, fp: u64): ?stack.LumenFrameHeader {
    c := &*env.s.agent_cx
    sp := c.vm_sp
    if fp != c.lumen_fp || fp % stack.VmStackCellBytes != 0 || c.js_depth == 0 ||
        sp > env.vs.CommittedBytes() || fp > sp || sp - fp < stack.LumenHeaderFixedCells * stack.VmStackCellBytes {
        return none
    }
    h := env.vs.ReadFrameHeader(fp)
    idx := stack.DecodeFrameFnIndex(h.code_cell)
    if h.code_cell != stack.EncodeLumenCodeCell(idx, true) || h.argc > u64(MaxArgs) ||
        h.caller_vm_sp % stack.VmStackCellBytes != 0 || (h.caller_vm_sp != 0 && h.caller_vm_sp >= fp) {
        return none
    }
    return some(h)
}

/// Runs the args-only Ray frame prepared by a generated caller (12 §3.8, J45).
/// Ray owns the frame return and undoes EnterRay's depth increment.
export AdapterRunRay(env: mut Env, fp: u64): word.Value {
    h := AdpFrame(&*env, fp) else {
        // The caller can restore its VM top after a refused frame. The short tail still owes its depth count.
        if env.s.agent_cx.js_depth != 0 {
            env.s.agent_cx.js_depth = env.s.agent_cx.js_depth -% 1
        }
        return InternalIn(env)
    }
    idx := stack.DecodeFrameFnIndex(h.code_cell)
    if idx >= env.code.CommittedLen() {
        return AdpRayFail(env, fp)
    }
    e := env.code.GetFunction(idx) else { return AdpRayFail(env, fp) }
    // The caller already selected EnterRay. A tier change at the prologue poll preserves the verified Lumen
    // image and the entry's A and R, so this invocation still runs Ray (CT8.2).
    kind := e.Kind()
    arity := e.Arity()
    regs := e.Regs()
    if kind == trusted.CodeKindNative || kind == trusted.CodeKindFnWasm || env.code.States().Verified(idx).IsNone() ||
        !AdpRayTarget(&*env, fp, h.caller_vm_sp, idx) ||
        stack.LumenFrameBytes(arity, regs, h.argc) != env.s.agent_cx.vm_sp - fp {
        return AdpRayFail(env, fp)
    }
    ray := env.ray else { return AdpRayFail(env, fp) }
    argc := Trunc[u32](h.argc)
    Prologue(mut *env.vs, fp, arity, regs, argc)
    // Ray's first safepoint can precede Step. Its return state is a generated record address, so restore the
    // suspended Ray pc from Cx instead of the low half of cell 2 that Step normally restores.
    caller_pc := env.s.agent_cx.lumen_pc
    env.s.agent_cx.lumen_pc = 0
    res := ray.RunIn(env, fp, 0)
    // RunIn may fail before Step takes ownership of the frame.
    if env.s.agent_cx.lumen_fp == fp && env.s.agent_cx.vm_sp > fp {
        _ = PopFrame(mut *env.s.agent_cx, &*env.vs, fp)
    }
    env.s.agent_cx.lumen_pc = caller_pc
    if (env.s.agent_cx.flags & cx.FlagIntegrity) != 0 {
        return word.Term
    }
    return res
}

// A failed entry guard can divert a compiled constructor to Ray before
// its first instruction. EnterJitConstruct already allocated the receiver
// and initialized its fields. Keep that receiver and new.target in the
// existing frame. Ordinary calls still have no new.target.
AdpRayTarget(env: &Env, fp: u64, caller: u64, idx: u32): bool {
    target := NewTargetArg(env, fp)
    if word.IsUndefined(target) { return true }
    if fp < RjeMarkerBytes || caller != fp -% RjeMarkerBytes ||
        !stack.IsNativeMarkerCell(env.vs.ReadFrameCell(caller, stack.CellCodeRecord)) ||
        !word.IsObject(ThisArg(env, fp)) || !HasFlag(env, target, shape.ShapeFlagConstructor) {
        return false
    }
    f := CalleeArg(env, fp)
    if !word.IsObject(f) { return false }
    obj := word.RefIndex(f)
    rec := LookShape(env, obj)
    if !cell.IsFunctionType(rec.instance_type) || (rec.flags & shape.ShapeFlagConstructor) == 0 ||
        env.s.bt.CellLoadRef32(env.s.c, obj, closure.OffCaptureCount, closure.OffFunctionIndex) != idx {
        return false
    }
    img := env.code.States().Verified(idx) else { return false }
    info := lumen.ImageFunction(img.Bytes()) else { return false }
    return info.kind == lumen.FunctionKind.BaseCtor || info.kind == lumen.FunctionKind.Normal
}

AdpRayFail(env: mut Env, fp: u64): word.Value {
    _ = PopFrame(mut *env.s.agent_cx, &*env.vs, fp)
    return InternalIn(env)
}

/// True when callee `f` is exactly native function `fn_index` for a plain [[Call]]: a callable, non-class function
/// object (not a Proxy, bound function or SharedStruct constructor) whose function index is `fn_index` and whose code
/// entry is native, as `Classify` would report `Kind.Native(fn_index)`. Reads only: nothing here allocates or reaches a
/// safepoint, so `f` needs no root (the root push and pop were a third of `Classify` on host-call-heavy
/// Helios loops). Any other callee goes through `Classify`.
AdpIsFrameNative(env: &Env, f: word.Value, fn_index: u32): bool {
    if !word.IsObject(f) || fn_index == env.natives.ScopeIndex() {
        return false
    }
    header := env.s.bt.ReadCell(env.s.c, word.RefIndex(f), cage.ObjectHeaderBytes) else { return false }
    rec := env.ss.Table().Ref(header.U32(cage.OffShapeId)).Header()
    t := rec.instance_type
    if (rec.flags & shape.ShapeFlagCallable) == 0 || !cell.IsFunctionType(t) || t == cell.InstanceClassConstructor {
        return false
    }
    fn_cell := header.Resize(closure.OffCaptureCount) else { return false }
    if fn_cell.U32(closure.OffFunctionIndex) != fn_index {
        return false
    }
    e := env.code.GetFunction(fn_index) else { return false }
    return e.Kind() == trusted.CodeKindNative
}

/// Calls a builtin or host function with the args-only frame prepared by a generated caller (12 §3.8).
/// The adapter epilogue owns the depth decrement. The generated caller owns the Lumen pop.
export AdapterCallNative(env: mut Env, fp: u64): word.Value {
    h := AdpFrame(&*env, fp) else { return InternalIn(env) }
    if stack.LumenFrameBytes(0, 0, h.argc) != env.s.agent_cx.vm_sp - fp ||
        NewTargetArg(&*env, fp) != word.Undefined {
        return InternalIn(env)
    }
    idx := stack.DecodeFrameFnIndex(h.code_cell)
    f := CalleeArg(&*env, fp)
    if AdpIsFrameNative(&*env, f, idx) {
        native := env.natives.Lookup(idx) else { return InternalIn(env) }
        res := RunNativeInRealm(env, fp, native)
        if (env.s.agent_cx.flags & cx.FlagIntegrity) != 0 {
            return word.Term
        }
        return res
    }
    match Classify(&*env, f, false) {
        Kind.Native(fn_index) {
            if fn_index != idx {
                return InternalIn(env)
            }
            native := env.natives.Lookup(fn_index) else { return InternalIn(env) }
            res := RunNativeInRealm(env, fp, native)
            if (env.s.agent_cx.flags & cx.FlagIntegrity) != 0 {
                return word.Term
            }
            return res
        }
        Kind.SharedStruct {
            return ThrowIn(env, ErrorKind.TypeError, "Constructor SharedStruct requires 'new'")
        }
        // OCT: bound and Proxy [[Call]] stays held pending a rooted argument handoff and depth ownership.
        _ { return InternalIn(env) }
    }
}
