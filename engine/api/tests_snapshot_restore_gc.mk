// Why: snapshot-restored strings must be pretenured in old/large space and pinned prototype cells must increment
// block pinned_count so nursery/old GC never leaves dangling references or selects pinned blocks for evacuation,
// and native host calls through classic bootstrap wrappers must attribute to the exact calling ES module ID.
// What: pool-free regression tests for snapshot-restored string/prototype GC bookkeeping and caller module attribution.
// How: captures snapshots with inline/overflow non-atom strings and custom prototypes, restores via EnterFromSnapshot
// and SpawnAgentFromSnapshotId, triggers nursery + old-space GC with HV1 verification, and checks NativeCallerModuleIdInEnv.

import oct_exec.agents
import oct_heap.halo
import oct_heap.word
import std.atomic
import std.dyn

struct SnapGcProbe {
    a: &Arena
    seen: atomic.Atomic[u32]
    failed: atomic.Atomic[u32]
    first_fail: atomic.Atomic[u32]
}

SnapGcProbe.New(a: &Arena): SnapGcProbe from a {
    return SnapGcProbe(
        a: a,
        seen: atomic.Atomic[u32].New(0),
        failed: atomic.Atomic[u32].New(0),
        first_fail: atomic.Atomic[u32].New(0),
    )
}

SnapGcProbe.Check(&self, ok: bool) {
    idx := self.seen.FetchAdd(1, atomic.Relaxed) +% 1
    if !ok {
        _ = self.failed.FetchAdd(1, atomic.Relaxed)
        _ = self.first_fail.CompareExchange(0, idx, atomic.Relaxed, atomic.Relaxed)
    }
}

SnapGcProbe.Passed(&self): bool {
    return self.seen.Load(atomic.Relaxed) > 0 && self.failed.Load(atomic.Relaxed) == 0
}

SnapGcEnterCheck(w: mut Inside, p_ref: mut &SnapGcProbe) {
    p := *p_ref
    // Trigger multiple nursery collections and overwrite freed nursery memory before reading restored strings.
    w.CollectGcKind(0)
    v := w.Eval("snap_gc_enter.js", """
        let junk = [];
        for (let i = 0; i < 4000; i++) {
            junk.push("overwrite_nursery_slot_" + i + "_" + (i * 7));
            if (junk.length > 64) junk = [];
        }
        (globalThis.box.inlineStr === "hello_inline_42" &&
         globalThis.box.ovStr === "hello_overflow_9999" &&
         globalThis.dictObj.k12 === "dict_val_12") ? 1 : 0;
    """) else {
        p.Check(false)
        return
    }
    p.Check(word.IsInt32(v) && word.UnboxInt32(v) == 1)
    hv := w.VerifyHeap() else {
        p.Check(false)
        return
    }
    p.Check(hv == 0)
    p.Check(!w.HeapLost())
}

SnapGcSpawnWorker(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    _ = arg
    if !sess.BeginJob() {
        return
    }
    // Force a nursery collection (the exact failure path triggered by StartMarking during public GC)
    // and verify the restored string survives both intact and HV1-clean.
    w.CollectGcKind(0)
    res := w.Eval("snap_gc_spawn.js", """
        let arr = [];
        for (let i = 0; i < 4000; i++) {
            arr.push("churn_" + i);
            if (arr.length > 64) arr = [];
        }
        (globalThis.box.inlineStr === "hello_inline_42" &&
         globalThis.box.ovStr === "hello_overflow_9999" &&
         globalThis.dictObj.k12 === "dict_val_12") ? 1 : 0;
    """) else {
        word.Undefined
    }
    sess.SetResult(res)
    _ = w.MicrotaskCheckpoint() else {}
    _ = sess.EndJob(&*w)
}

SnapGcBody(e: mut Engine, sc: &Scope, p: &SnapGcProbe into sc) {
    _ = sc
    a := p.a
    opts := ClusterOptions.Default()
    var cl := e.NewCluster(a, opts) else {
        p.Check(false)
        return
    }
    defer cl.Close(mut *e)

    src := """
    const mk = (prefix, n) => prefix + "_" + String(n);
    globalThis.box = {
        inlineStr: mk("hello_inline", 42),
        p1: 1, p2: 2, p3: 3, p4: 4, p5: 5, p6: 6, p7: 7, p8: 8,
        p9: 9, p10: 10, p11: 11, p12: 12, p13: 13, p14: 14, p15: 15, p16: 16,
        ovStr: mk("hello_overflow", 9999),
    };
    const d = {};
    for (let i = 0; i < 40; i++) {
        d["k" + i] = mk("dict_val", i);
    }
    delete d.k0;
    globalThis.dictObj = d;
    """
    snap := cl.CaptureAppSnapshot(&*e, a, opts, some(src)) else {
        p.Check(false)
        return
    }

    // 1. Direct EnterFromSnapshot path.
    var p_in := p
    census := cl.EnterFromSnapshot(&*e, a, snap, some(64), mut p_in, SnapGcEnterCheck) else {
        p.Check(false)
        return
    }
    p.Check(census.leaked_blocks == 0)

    // 2. SpawnAgentFromSnapshotId path with verify_hv1 = true.
    sid := cl.InstallSnapshot(&*e, snap) else {
        p.Check(false)
        return
    }
    var sopts := AgentSpawnOptions.Default()
    sopts.verify_hv1 = true
    ag := cl.SpawnAgentFromSnapshotId(&*e, sopts, sid, 0, SnapGcSpawnWorker) else {
        p.Check(false)
        return
    }
    defer ag.Close()
    var no_exit: ?AgentExitEntry = none
    exit_opt := ag.Wait(&*e, e.Io()) else { no_exit }
    if entry := exit_opt {
        p.Check(entry.exit.reason == agents.ExitReason.Returned)
        p.Check(word.IsInt32(entry.result_word) && word.UnboxInt32(entry.result_word) == 1)
    } else {
        p.Check(false)
    }
    p.Check(cl.AllHv1Ok(&*e))
}

test "snapshot-restored strings are pretenured and survive nursery GC with HV1 clean" (sys: &System) {
    var probe := SnapGcProbe.New(sys.arena)
    opts := Options(
        simulated: false,
        checks: ChecksRecord(slot: 0, stress: halo.StressVerifyHeap),
        coverage: 0,
        nursery_blocks: 8,
        cluster_inbox_slots: 0,
    )
    RunWithHeap[&SnapGcProbe](sys.arena, sys.heap, sys.io, opts, &probe, SnapGcBody).Must()
    if !probe.Passed() {
        sys.PrintErr("snap-gc FAIL: seen={s} failed={f} first_fail={ff}\n", (
            s: probe.seen.Load(atomic.Relaxed),
            f: probe.failed.Load(atomic.Relaxed),
            ff: probe.first_fail.Load(atomic.Relaxed),
        )) else {}
    }
    Assert(probe.Passed())
}

SnapGcPinCheck(w: mut Inside, p_ref: mut &SnapGcProbe) {
    p := *p_ref
    // Verify the restored custom prototype's block has pinned_count > 0.
    proto_w := w.Eval("snap_pin_proto.js", "globalThis.customProto") else {
        p.Check(false)
        return
    }
    p.Check(word.IsObject(proto_w))
    pidx := word.RefIndex(proto_w)
    desc := w.env.s.bt.GetDesc(pidx >> 12)
    p.Check(desc.pinned_count >= 1)

    // Verify the restored global object's custom prototype's block also has pinned_count > 0.
    gp_w := w.Eval("snap_pin_gp.js", "Object.getPrototypeOf(globalThis)") else {
        p.Check(false)
        return
    }
    p.Check(word.IsObject(gp_w))
    gp_idx := word.RefIndex(gp_w)
    gp_desc := w.env.s.bt.GetDesc(gp_idx >> 12)
    p.Check(gp_desc.pinned_count >= 1)

    // Trigger full old-space cycle with StressEvacuateAll and verify HV1 + prototype intact.
    w.CollectGcKind(2)
    p.Check(!w.HeapLost())
    v := w.Eval("snap_pin_after.js", "(Object.getPrototypeOf(globalThis.child) === globalThis.customProto && globalThis.child.tag === 'proto_ok' && globalThis.fromGlobalProto === 909) ? 1 : 0") else {
        p.Check(false)
        return
    }
    p.Check(word.IsInt32(v) && word.UnboxInt32(v) == 1)
    hv := w.VerifyHeap() else {
        p.Check(false)
        return
    }
    p.Check(hv == 0)
}

SnapGcPinBody(e: mut Engine, sc: &Scope, p: &SnapGcProbe into sc) {
    _ = sc
    a := p.a
    opts := ClusterOptions.Default()
    var cl := e.NewCluster(a, opts) else {
        p.Check(false)
        return
    }
    defer cl.Close(mut *e)

    src := """
    globalThis.customProto = { tag: "proto_" + "ok" };
    globalThis.child = Object.create(globalThis.customProto);
    const gp = Object.create(Object.getPrototypeOf(globalThis));
    gp.fromGlobalProto = 909;
    Object.setPrototypeOf(globalThis, gp);
    """
    snap := cl.CaptureAppSnapshot(&*e, a, opts, some(src)) else {
        p.Check(false)
        return
    }
    var p_in := p
    census := cl.EnterFromSnapshot(&*e, a, snap, some(65), mut p_in, SnapGcPinCheck) else {
        p.Check(false)
        return
    }
    p.Check(census.leaked_blocks == 0)
}

test "snapshot-restored prototypes increment block pinned_count for evacuation" (sys: &System) {
    var probe := SnapGcProbe.New(sys.arena)
    opts := Options(
        simulated: false,
        checks: ChecksRecord(slot: 0, stress: halo.StressVerifyHeap | halo.StressEvacuateAll),
        coverage: 0,
        nursery_blocks: 8,
        cluster_inbox_slots: 0,
    )
    Run[&SnapGcProbe](sys.arena, sys.io, opts, &probe, SnapGcPinBody).Must()
    if !probe.Passed() {
        sys.PrintErr("snap-pin FAIL: seen={s} failed={f} first_fail={ff}\n", (
            s: probe.seen.Load(atomic.Relaxed),
            f: probe.failed.Load(atomic.Relaxed),
            ff: probe.first_fail.Load(atomic.Relaxed),
        )) else {}
    }
    Assert(probe.Passed())
}

const CallerAttrAppModId: u32 = 1001
const CallerAttrDepModId: u32 = 1002

HostCallerAttrMod(env: mut NativeEnv, fp: u64): word.Value {
    return word.BoxInt32(Cast[i32](NativeCallerModuleIdInEnv(env, fp)))
}

CallerAttrResolve(
    host_opt: ?dyn.SharedRef,
    ctx_word: u64,
    env: mut NativeEnv,
    referrer_id: u32,
    spec_word: word.Value,
    attrs_word: word.Value,
    out_id: mut u32,
): HostModuleStatus {
    _ = host_opt
    _ = ctx_word
    _ = referrer_id
    _ = attrs_word
    var sc := env.scratch.Sub() else { return HostModuleStatus.Unsupported }
    defer sc.Free()
    var buf := List[u8].New(&sc)
    if !CapiReadStringInEnv(env, spec_word, mut buf) {
        return HostModuleStatus.Unsupported
    }
    s := str.From(buf.Items()) else { return HostModuleStatus.Unsupported }
    if s == "app.js" {
        *out_id = CallerAttrAppModId
        return HostModuleStatus.Ok
    }
    if s == "./dep.js" {
        *out_id = CallerAttrDepModId
        return HostModuleStatus.Ok
    }
    return HostModuleStatus.Unsupported
}

CallerAttrLoad(
    host_opt: ?dyn.SharedRef,
    ctx_word: u64,
    env: mut NativeEnv,
    mod_id: u32,
    out: mut HostModuleSource,
): HostModuleStatus {
    _ = host_opt
    _ = ctx_word
    _ = env
    out.kind = HostModuleKind.Js
    if mod_id == CallerAttrAppModId {
        src := """
        import { depCall, depCallCb } from "./dep.js";
        export const direct = globalThis.__callerMod();
        export const fromDep = depCall();
        export const fromAppCb = depCallCb(() => globalThis.__callerMod());
        """
        out.bytes.Extend(src.AsBytes()) else { return HostModuleStatus.Unsupported }
        return HostModuleStatus.Ok
    }
    if mod_id == CallerAttrDepModId {
        src := """
        export function depCall() { return globalThis.__callerMod(); }
        export function depCallCb(cb) { return cb(); }
        """
        out.bytes.Extend(src.AsBytes()) else { return HostModuleStatus.Unsupported }
        return HostModuleStatus.Ok
    }
    return HostModuleStatus.Unsupported
}

CallerAttrInside(w: mut Inside, p_ref: mut &SnapGcProbe) {
    p := *p_ref
    // Classic script wrapper mimics bootstrap prelude natives calling into host hooks.
    fn_res := w.NewCapiHostFunction("__rawCallerMod", 0, false, HostCallerAttrMod) else {
        p.Check(false)
        return
    }
    w.SetGlobal("__rawCallerMod", fn_res.val) else {
        p.Check(false)
        return
    }
    _ = w.Eval("caller_attr_wrap.js", "globalThis.__callerMod = function () { return __rawCallerMod(); };") else {
        p.Check(false)
        return
    }
    // Called from classic script -> 0.
    v0 := w.Eval("caller_attr_script.js", "__callerMod()") else {
        p.Check(false)
        return
    }
    p.Check(word.IsInt32(v0) && word.UnboxInt32(v0) == 0)

    ns := w.ImportModule("app.js") else {
        p.Check(false)
        return
    }
    d := w.GetPropertyNamed(ns, "direct") else {
        p.Check(false)
        return
    }
    fd := w.GetPropertyNamed(ns, "fromDep") else {
        p.Check(false)
        return
    }
    cb := w.GetPropertyNamed(ns, "fromAppCb") else {
        p.Check(false)
        return
    }
    p.Check(word.IsInt32(d) && word.UnboxInt32(d) == Cast[i32](CallerAttrAppModId))
    p.Check(word.IsInt32(fd) && word.UnboxInt32(fd) == Cast[i32](CallerAttrDepModId))
    p.Check(word.IsInt32(cb) && word.UnboxInt32(cb) == Cast[i32](CallerAttrAppModId))
}

CallerAttrBody(e: mut Engine, sc: &Scope, p: &SnapGcProbe into sc) {
    _ = sc
    var cl := e.NewCluster(p.a, ClusterOptions.Default()) else {
        p.Check(false)
        return
    }
    defer cl.Close(mut *e)
    mh := HostModuleHooks(
        host: none,
        ctx: 0,
        resolve_module: some(CallerAttrResolve),
        load_module: some(CallerAttrLoad),
        init_import_meta: none,
        import_dynamic: none,
        ensure_can_compile_strings: none,
    )
    hooks := EnterHooks(event_loop: none, module_hooks: some(mh), promise_rejection: none, buffer_host: none)
    var p_in := p
    _ = cl.EnterWithHooks(&*e, p.a, none, hooks, mut p_in, CallerAttrInside) else {
        p.Check(false)
        return
    }
}

test "NativeCallerModuleIdInEnv attributes native calls across classic wrappers to exact ES module id" (sys: &System) {
    var probe := SnapGcProbe.New(sys.arena)
    Run[&SnapGcProbe](sys.arena, sys.io, Options.Default(), &probe, CallerAttrBody).Must()
    Assert(probe.Passed())
}
