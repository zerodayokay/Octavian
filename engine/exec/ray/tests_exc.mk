// Why: Tests Ray's exception-table unwinding on `EXC` and `TERM` across nested `try`/`catch`/`finally` frames.
// What: One `test` block verifying that `EXC` resumes the innermost `catch` or `finally` around a call while `TERM` bypasses handlers.
// How: Uses a custom `ExcProbe` frame loop over hand-built Lumen `CodeBuilder` functions to verify innermost handler selection, `TERM` bypassing handlers, and frame/realm restoration.

import oct_front.lumen
import oct_front.spectrum.ops
import oct_front.spectrum.sem
import oct_heap.roots
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import oct_platform.vm
import ray_gen
import rt
import runtime

// The realm the walk tests start in; Push enters 0x100 past its caller's, so a frame at depth d runs in
// ExcRealm + 0x100 * d.
const ExcRealm: uint = 0x7000

// The thrown value the thrower function raises.
const Thrown: i32 = 7

// A frame loop for the walk tests: a handler's first instruction, GetPending,
// answers its own offset when the walk left the state 2.5 promises (the thrown value, or Run's internal error, still
// pending for it, the frame the top one, in its own realm at its depth); a function beginning with LdNull
// ends with TERM, as a taken terminate does; every other frame runs ray_gen's arms.
ExcProbe(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, consts: []u8, code: []u8, pc: u32, thrown: mut u32): word.Value {
    if code[Cast[int](pc)] == ops.OpCode(ops.Op.GetPending) {
        c := h.Cx()
        internal := if kind := runtime.PlaceholderKind(c.pending) { kind == runtime.ErrorKind.Internal } else { false }
        ok := (c.pending == word.BoxInt32(Thrown) || internal) && c.lumen_fp == fp && c.realm == ExcRealm + 0x100 * Cast[uint](c.js_depth)
        if ok {
            return word.BoxInt32(Cast[i32](pc))
        }
        *thrown = pc
        return rt.Fallback
    }
    if code[0] == ops.OpCode(ops.Op.LdNull) {
        *thrown = pc
        return word.Term
    }
    return ray_gen.RunFrame(h, vs, fp, consts, code, pc, thrown)
}

// A thrower whose own `try` covers its Throw: [try:] LdInt r1, 7; Throw r1; [end:] handler.
SelfCatch(a: &Arena): lumen.LumenError!lumen.CodeBuilder from a {
    var cb := Fn(a, 3)
    t := try NewTry(mut cb)
    try cb.BindLabel(t.start)
    _ = try cb.Emit(ops.Op.LdInt, [lumen.OpReg(1), lumen.OpImm(Thrown)][..])
    _ = try cb.Emit(ops.Op.Throw, [lumen.OpReg(1)][..])
    try cb.BindLabel(t.end)
    try EmitHandler(mut cb, t.handler)
    try cb.AddHandler(t.start, t.end, t.handler, lumen.HandlerKind.Catch)
    return cb
}

// The labels of a caller's `try`: the range's two bounds and the handler.
struct TryLabels {
    start: lumen.LabelId
    end: lumen.LabelId
    handler: lumen.LabelId
}

NewTry(cb: mut lumen.CodeBuilder): lumen.LumenError!TryLabels {
    return TryLabels(start: try cb.NewLabel(), end: try cb.NewLabel(), handler: try cb.NewLabel())
}

// Call r1 at offset 0, the call instruction a callee's cell 2 names.
EmitCall(cb: mut lumen.CodeBuilder): lumen.LumenError!void {
    slot := try cb.AllocSlot(sem.SlotKind.Call)
    _ = try cb.Emit(ops.Op.Call, [lumen.OpReg(1), lumen.OpReg(2), lumen.OpReg(0), lumen.OpRegRun(3, 0), lumen.OpSlot(slot)][..])
}

// A handler: GetPending r2, r3; Return r3.
EmitHandler(cb: mut lumen.CodeBuilder, at: lumen.LabelId): lumen.LumenError!void {
    try cb.BindLabel(at)
    _ = try cb.Emit(ops.Op.GetPending, [lumen.OpReg(2), lumen.OpReg(3)][..])
    _ = try cb.Emit(ops.Op.Return, [lumen.OpReg(3)][..])
}

// A caller whose Call at 0 lies inside one `try` of `kind` when `covered`, else before it:
// [try:] Call; [try:] LdInt r1, 1; [end:] Return r1; handler.
OneTry(a: &Arena, kind: lumen.HandlerKind, covered: bool): lumen.LumenError!lumen.CodeBuilder from a {
    var cb := Fn(a, 3)
    t := try NewTry(mut cb)
    if covered {
        try cb.BindLabel(t.start)
    }
    try EmitCall(mut cb)
    if !covered {
        try cb.BindLabel(t.start)
    }
    _ = try cb.Emit(ops.Op.LdInt, [lumen.OpReg(1), lumen.OpImm(1)][..])
    try cb.BindLabel(t.end)
    _ = try cb.Emit(ops.Op.Return, [lumen.OpReg(1)][..])
    try EmitHandler(mut cb, t.handler)
    try cb.AddHandler(t.start, t.end, t.handler, kind)
    return cb
}

// A caller whose Call at 0 lies in an inner `catch` nested in an outer `finally` that also covers the LdInt after
// it, the inner entry first (2.5's order): Call; [inner end:] LdInt r1, 1; [outer end:] Return r1; inner handler;
// outer handler.
Nested(a: &Arena): lumen.LumenError!lumen.CodeBuilder from a {
    var cb := Fn(a, 3)
    inner := try NewTry(mut cb)
    outer := try NewTry(mut cb)
    try cb.BindLabel(outer.start)
    try cb.BindLabel(inner.start)
    try EmitCall(mut cb)
    try cb.BindLabel(inner.end)
    _ = try cb.Emit(ops.Op.LdInt, [lumen.OpReg(1), lumen.OpImm(1)][..])
    try cb.BindLabel(outer.end)
    _ = try cb.Emit(ops.Op.Return, [lumen.OpReg(1)][..])
    try EmitHandler(mut cb, inner.handler)
    try EmitHandler(mut cb, outer.handler)
    try cb.AddHandler(inner.start, inner.end, inner.handler, lumen.HandlerKind.Catch)
    try cb.AddHandler(outer.start, outer.end, outer.handler, lumen.HandlerKind.Finally)
    return cb
}

// Function `idx`'s exception table, decoded by Lumen's reader from its verified image, never by HandlerAt.
TableOf(a: &Arena, ct: &trusted.CodeTable, idx: u32): lumen.LumenError!List[lumen.ExceptionHandler] from a {
    // INVARIANT TEST-tests_exc: every caller passes a function it published, so its verified image exists.
    img := ct.States().Verified(idx).Must()
    rec := try lumen.ReadImage(a, img.Bytes())
    var out := List[lumen.ExceptionHandler].New(a)
    for e in rec.handlers.Items() {
        try out.Push(e)
    }
    return out
}

test "Ray's table walk: EXC resumes the innermost catch or finally around the call, TERM none (03 2.5, LB9, RY5)" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var ts := try trusted.TrustedSpace.New(&a, mut res_tbl, 31, 1024 * 1024)
    var pool := trusted.TrustedPool.New(mut ts, &res_tbl)
    var cta := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    (table, cap) := trusted.CodeTable.NewWithVerifyCap(16, 16).Must()
    var ct := table
    var vs := stack.VmStack.New(stack.DefaultVmStackReserveBytes, stack.DefaultVmStackInitCommitBytes).Must()
    var c_blk := trusted.AgentBlock.NewUnpublished().Must()
    defer {
        _ = c_blk.Free()
    }
    var c := c_blk.Split()
    pk_c := c.AgentPoke()
    Assert(runtime.StartAgentLimits(c.CxMut(), pk_c, &vs))
    c.CxMut().realm = ExcRealm

    // The thrower: LdInt r1, 7; Throw r1. The terminated function: LdNull r1; Return r1 (ExcProbe ends it with TERM).
    var th := Fn(&a, 1)
    _ = th.Emit(ops.Op.LdInt, [lumen.OpReg(1), lumen.OpImm(Thrown)][..]).Must()
    _ = th.Emit(ops.Op.Throw, [lumen.OpReg(1)][..]).Must()
    thrower := Publish(mut ct, &cap, &cta, &a, mut th).Must()
    var tm := Fn(&a, 1)
    _ = tm.Emit(ops.Op.LdNull, [lumen.OpReg(1)][..]).Must()
    _ = tm.Emit(ops.Op.Return, [lumen.OpReg(1)][..]).Must()
    terminated := Publish(mut ct, &cap, &cta, &a, mut tm).Must()
    // A caller with no `try`: Call; Return r1.
    var pl := Fn(&a, 3)
    EmitCall(mut pl).Must()
    _ = pl.Emit(ops.Op.Return, [lumen.OpReg(1)][..]).Must()
    plain := Publish(mut ct, &cap, &cta, &a, mut pl).Must()
    var ca := OneTry(&a, lumen.HandlerKind.Catch, true).Must()
    catcher := Publish(mut ct, &cap, &cta, &a, mut ca).Must()
    var fi := OneTry(&a, lumen.HandlerKind.Finally, true).Must()
    finalizer := Publish(mut ct, &cap, &cta, &a, mut fi).Must()
    var ou := OneTry(&a, lumen.HandlerKind.Catch, false).Must()
    outside := Publish(mut ct, &cap, &cta, &a, mut ou).Must()
    var ne := Nested(&a).Must()
    nested := Publish(mut ct, &cap, &cta, &a, mut ne).Must()
    // A function with no verified code, which only a corrupt frame names: returning into it is an internal error.
    var uv := Fn(&a, 1)
    _ = uv.Emit(ops.Op.LdInt, [lumen.OpReg(1), lumen.OpImm(1)][..]).Must()
    _ = uv.Emit(ops.Op.Return, [lumen.OpReg(1)][..]).Must()
    uv_rec := uv.Build().Must()
    unverified := lumen.MakeFunction(mut ct, &cta, &a, &uv_rec).Must()
    // A callee that returns: LdInt r1, 42; Return r1.
    var rv := Fn(&a, 1)
    _ = rv.Emit(ops.Op.LdInt, [lumen.OpReg(1), lumen.OpImm(42)][..]).Must()
    _ = rv.Emit(ops.Op.Return, [lumen.OpReg(1)][..]).Must()
    returner := Publish(mut ct, &cap, &cta, &a, mut rv).Must()
    var sc := SelfCatch(&a).Must()
    self_catch := Publish(mut ct, &cap, &cta, &a, mut sc).Must()

    var h := roots.Heap.Of(mut c)
    before := SaveOf(h.Cx())
    Assert(before.depth == 0)

    // EXC from a callee resumes the caller's catch, then the finally of another caller, at the handler Lumen's table
    // names, the callee popped and the caller's realm and depth back (ExcProbe); the handler's Return ends Run with
    // its value and unwound frame/realm state.
    for f in [catcher, finalizer] {
        h.CxMut().pending = word.Undefined
        base := Push(mut h, mut vs, &ct, f, 0).Must()
        inner := Push(mut h, mut vs, &ct, thrower, 0).Must()
        want := TableOf(&a, &ct, f).Must().Items()[0].handler_pc
        Assert(RunWith(ExcProbe, mut h, mut vs, &ct, base, inner, 0) == word.BoxInt32(Cast[i32](want)))
        Assert(Same(h.Cx(), before))
    }

    // TERM matches neither a catch nor a finally: Run ends with TERM, every frame popped, no handler run.
    for f in [catcher, finalizer] {
        h.CxMut().pending = word.Undefined
        base := Push(mut h, mut vs, &ct, f, 0).Must()
        inner := Push(mut h, mut vs, &ct, terminated, 0).Must()
        Assert(RunWith(ExcProbe, mut h, mut vs, &ct, base, inner, 0) == word.Term)
        Assert(h.Cx().pending == word.Undefined)
        Assert(Same(h.Cx(), before))
    }

    // A call before the `try`'s range matches nothing: EXC reaches Run's caller with the value pending.
    h.CxMut().pending = word.Undefined
    ob := Push(mut h, mut vs, &ct, outside, 0).Must()
    oi := Push(mut h, mut vs, &ct, thrower, 0).Must()
    Assert(RunWith(ExcProbe, mut h, mut vs, &ct, ob, oi, 0) == word.Exc)
    Assert(h.Cx().pending == word.BoxInt32(Thrown))
    Assert(Same(h.Cx(), before))

    // Through a frame with no handler to the innermost of two nested entries: the inner catch, not the outer finally.
    h.CxMut().pending = word.Undefined
    nb := Push(mut h, mut vs, &ct, nested, 0).Must()
    _ = Push(mut h, mut vs, &ct, plain, 0).Must()
    ni := Push(mut h, mut vs, &ct, thrower, 0).Must()
    table_n := TableOf(&a, &ct, nested).Must()
    entries := table_n.Items()
    Assert(entries.Len() == 2 && entries[0].kind == lumen.HandlerKind.Catch && entries[1].kind == lumen.HandlerKind.Finally)
    Assert(RunWith(ExcProbe, mut h, mut vs, &ct, nb, ni, 0) == word.BoxInt32(Cast[i32](entries[0].handler_pc)))
    Assert(Same(h.Cx(), before))
    // And TERM through both entries and the frame between.
    h.CxMut().pending = word.Undefined
    tb := Push(mut h, mut vs, &ct, nested, 0).Must()
    _ = Push(mut h, mut vs, &ct, plain, 0).Must()
    ti := Push(mut h, mut vs, &ct, terminated, 0).Must()
    Assert(RunWith(ExcProbe, mut h, mut vs, &ct, tb, ti, 0) == word.Term)
    Assert(Same(h.Cx(), before))

    // A return into a caller with no verified code raises the internal error there, and the catch below takes it;
    // the value that return carried dies with that frame, so the handler runs and the Call never completes.
    h.CxMut().pending = word.Undefined
    ub := Push(mut h, mut vs, &ct, catcher, 0).Must()
    _ = Push(mut h, mut vs, &ct, unverified, 0).Must()
    ui := Push(mut h, mut vs, &ct, returner, 0).Must()
    want_u := TableOf(&a, &ct, catcher).Must().Items()[0].handler_pc
    Assert(RunWith(ExcProbe, mut h, mut vs, &ct, ub, ui, 0) == word.BoxInt32(Cast[i32](want_u)))
    Assert(runtime.PlaceholderKind(h.Cx().pending).Must() == runtime.ErrorKind.Internal)
    Assert(Same(h.Cx(), before))

    // A throw inside a `try` of the throwing function itself (the innermost frame): the frame loop hands Run
    // the Throw's offset, so the function's own catch takes it, alone as Run's base and above a caller whose catch
    // also covers its call; there the callee's handler returns into the Call and the caller goes on to return 1.
    h.CxMut().pending = word.Undefined
    sb := Push(mut h, mut vs, &ct, self_catch, 0).Must()
    want_s := TableOf(&a, &ct, self_catch).Must().Items()[0].handler_pc
    Assert(RunWith(ExcProbe, mut h, mut vs, &ct, sb, sb, 0) == word.BoxInt32(Cast[i32](want_s)))
    Assert(Same(h.Cx(), before))
    h.CxMut().pending = word.Undefined
    cb := Push(mut h, mut vs, &ct, catcher, 0).Must()
    ci := Push(mut h, mut vs, &ct, self_catch, 0).Must()
    Assert(RunWith(ExcProbe, mut h, mut vs, &ct, cb, ci, 0) == word.BoxInt32(1))
    Assert(Same(h.Cx(), before))

    // HandlerAt over the same image: the first entry holding the offset, half-open ranges, and none past every range
    // or for a cut image.
    img_n := ct.States().Verified(nested).Must()
    img := img_n.Bytes()
    img_p := ct.States().Verified(plain).Must()
    Assert(HandlerAt(img, 0).Must() == entries[0].handler_pc)
    Assert(HandlerAt(img, entries[0].end_pc).Must() == entries[1].handler_pc)
    Assert(HandlerAt(img, entries[1].end_pc).IsNone())
    Assert(HandlerAt(img[0..lumen.ImageCodeOffset], 0).IsNone())
    Assert(HandlerAt(img_p.Bytes(), 0).IsNone())

    vs.Release()
    _ = ct.FreeImages(&cta)
    ct.ReleaseWithVerifyCap(cap)
    census := cta.Release()
    Assert(census.leaked_blocks == 0)
    pool.Close()
    Assert(ts.Teardown(mut res_tbl) == 0)
}
