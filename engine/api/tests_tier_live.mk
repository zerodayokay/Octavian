import oct_exec.regex
import oct_exec.runtime
import oct_front.prism.regexp
import oct_heap.halo
import oct_heap.trusted
import oct_heap.word
import oct_jit.helios
import oct_jit.helios_ir
import oct_jit.layout
import oct_jit.rt
import oct_object.protector
import oct_object.realm
import oct_platform.vm
import std.atomic
import std.proc

const TierLiveChildMultiMode: str = "tier-live-child-multi"
const TierLiveChildDeoptMode: str = "tier-live-child-deopt"
const TierLiveChildRegexMode: str = "tier-live-child-regex"
const TierLiveChildGlintOsrMode: str = "tier-live-child-glint-osr"
const TierLiveChildGcStressMode: str = "tier-live-child-gc-stress"
const TierLiveChildRxSpawnMode: str = "tier-live-child-rx-spawn"

type TierLiveChildBody = fn(mut Inside, mut int): bool

view struct TierLiveChildState {
    a: &Arena
    body: TierLiveChildBody
    status: int
}

view struct TierLiveChildEntry {
    body: TierLiveChildBody
    stage: int
    ok: bool
}

TierLiveChildOptions(): Options {
    return Options(
        simulated: false,
        checks: ChecksRecord(slot: 0, stress: halo.StressVerifyHeap),
        coverage: 0,
        nursery_blocks: 8,
        cluster_inbox_slots: 0,
    )
}

TierLiveChildRoot(e: mut Engine, sc: &Scope, st: mut TierLiveChildState) {
    _ = sc
    before := e.LiveReservations()
    var cl := e.NewCluster(st.a, ClusterOptions.Default()) else {
        st.status = 11
        return
    }
    if cl.Lockdown() {
        cl.Close(e)
        st.status = 12
        return
    }
    var entry := TierLiveChildEntry(body: st.body, stage: 0, ok: false)
    leak := cl.Enter(&*e, st.a, none, mut entry, TierLiveChildEnter) else {
        cl.Close(e)
        st.status = 13
        return
    }
    cl.Close(e)
    if !entry.ok {
        st.status = 20 + entry.stage
        return
    }
    if vm.CodeRegionCount() != 0 {
        st.status = 14
        return
    }
    if leak.leaked_blocks != 0 || leak.leaked_bytes != 0 || e.LiveReservations() != before {
        st.status = 15
        return
    }
    st.status = 0
}

TierLiveChildEnter(w: mut Inside, st: mut TierLiveChildEntry) {
    if w.env.ray.IsNone() || w.env.tier.IsNone() || w.env.first_glint_budget.IsSome() ||
        !w.env.s.nursery.Attached() || vm.CodeRegionCount() != 0 {
        st.stage = 90
        return
    }
    st.ok = st.body(w, mut st.stage) && !w.HeapLost()
}

TierLiveCheckMulti(w: mut Inside, stage: mut int): bool {
    *stage = 1
    stats0 := TierStats(&w.env) else { return false }
    if stats0.helios_fns != 0 || stats0.rx_compiled != 0 || vm.CodeRegionCount() != 0 {
        return false
    }
    *stage = 2
    _ = w.Eval("tier-live.js", "'use strict'; function fold36() { return 17 + 19; } function fold100() { return 1 + 99; } function pick2(a, b) { return b; }") else { return false }
    if w.TakeException() != word.Undefined {
        return false
    }
    *stage = 3
    fn1 := FindGlobalJsFn(mut w.env, "fold36") else { return false }
    fn2 := FindGlobalJsFn(mut w.env, "fold100") else { return false }
    fn3 := FindGlobalJsFn(mut w.env, "pick2") else { return false }

    c_obj := realm.ChainCellForIntrinsic(realm.IntrinsicId.ObjectProto)
    c_arr := realm.ChainCellForIntrinsic(realm.IntrinsicId.ArrayProto)
    c_fun := realm.ChainCellForIntrinsic(realm.IntrinsicId.FunctionProto)
    var p_empty: [0]helios.SiteProfile = []

    *stage = 4
    idx1 := TierUpJsFn(mut w.env, fn1, helios.PipelineMode.O1, &p_empty, c_obj) else { return false }
    *stage = 5
    idx2 := TierUpJsFn(mut w.env, fn2, helios.PipelineMode.O2, &p_empty, c_arr) else { return false }
    *stage = 6
    idx3 := TierUpJsFn(mut w.env, fn3, helios.PipelineMode.O2, &p_empty, c_fun) else { return false }
    *stage = 7
    if idx1 == idx2 || idx2 == idx3 || idx1 == idx3 || vm.CodeRegionCount() != 1 {
        return false
    }
    if (TierCodeIndexOf(&w.env, fn1) else { return false }) != idx1 ||
        (TierCodeIndexOf(&w.env, fn2) else { return false }) != idx2 ||
        (TierCodeIndexOf(&w.env, fn3) else { return false }) != idx3 {
        return false
    }
    e1 := w.env.code.GetFunction(fn1) else { return false }
    e2 := w.env.code.GetFunction(fn2) else { return false }
    e3 := w.env.code.GetFunction(fn3) else { return false }
    if e1.Kind() != trusted.CodeKindFnHeliosO1 ||
        e2.Kind() != trusted.CodeKindFnHeliosO2 ||
        e3.Kind() != trusted.CodeKindFnHeliosO2 {
        return false
    }

    *stage = 8
    // Exercise Validate -> DepValid -> fast path -> Validate moving nursery GC + HV1 across all 3 functions.
    if !TierSetGcPolicy(&w.env, true, false) {
        return false
    }
    col0 := runtime.CollectionCount(&w.env)
    r1 := w.Eval("tier-live.js", "fold36();") else { return false }
    s1 := TierStats(&w.env) else { return false }
    *stage = 9
    if r1 != word.BoxInt32(36) || s1.validate_calls != 1 || s1.gc_collections != 1 ||
        !s1.collect_ok || runtime.CollectionCount(&w.env) != col0 + 1 {
        return false
    }
    *stage = 10
    // Second call with unchanged DepValid must skip re-validating and avoid GC.
    r1b := w.Eval("tier-live.js", "fold36();") else { return false }
    s1b := TierStats(&w.env) else { return false }
    if r1b != word.BoxInt32(36) || s1b.validate_calls != 1 || s1b.gc_collections != 1 {
        return false
    }
    *stage = 11
    r2 := w.Eval("tier-live.js", "fold100();") else { return false }
    r3 := w.Eval("tier-live.js", "pick2(11, 55);") else { return false }
    r3u := w.Eval("tier-live.js", "pick2(11);") else { return false }
    s2 := TierStats(&w.env) else { return false }
    if r2 != word.BoxInt32(100) || r3 != word.BoxInt32(55) || r3u != word.Undefined ||
        s2.helios_fns != 3 || s2.validate_calls != 3 || s2.gc_collections != 3 ||
        !s2.collect_ok || runtime.CollectionCount(&w.env) != col0 + 3 {
        return false
    }

    *stage = 12
    _ = TierSetGcPolicy(&w.env, false, false)
    batch := w.Eval("tier-live.js", "fold36() + fold100() + pick2(0, -16);") else { return false }
    s3 := TierStats(&w.env) else { return false }
    return batch == word.BoxInt32(120) && s3.validate_calls == 3 &&
        s3.exit_calls == 0 && w.TakeException() == word.Undefined
}

TierLiveBuildGuardGraph(a: &Arena, g: mut helios_ir.Graph, arity: u16, regs: u16, expect: i32, ret_val: i32): layout.CompileError!void {
    b0 := try g.AddBlock()
    p0 := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamClosure, helios_ir.NoInputs)
    argc := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Word64, helios_ir.ParamArgc, helios_ir.NoInputs)
    nt := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamNewTarget, helios_ir.NoInputs)
    th := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamThis, helios_ir.NoInputs)
    arg0 := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    undef := try g.AddImm(b0, helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, word.Undefined, helios_ir.NoInputs)
    nvalues := helios_ir.FsRegs + int(arity) + int(regs)
    var values := a.Slice[helios_ir.NodeId](nvalues) else { fail layout.CompileError(kind: layout.CompileErrorKind.Limit) }
    values.Fill(undef)
    values[helios_ir.FsCallee] = p0
    values[helios_ir.FsArgc] = argc
    values[helios_ir.FsNewTarget] = nt
    values[helios_ir.FsThis] = th
    if arity > 0 {
        values[helios_ir.FsRegs] = arg0
    }
    fs0 := try g.InternFrameState(0, 0, helios_ir.NoFrameState, helios_ir.NoReg, values[..])
    c_exp := try g.AddImm(b0, helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, word.BoxInt32(expect), helios_ir.NoInputs)
    eq := try g.Add(b0, helios_ir.Op.TaggedEq, helios_ir.Rep.Bit, &[arg0, c_exp])
    chk := try g.Add(b0, helios_ir.Op.Guard, helios_ir.Rep.None, &[eq])
    try g.SetCheckKind(chk, helios_ir.CheckKind.Int32)
    try g.SetFrameState(chk, fs0)
    try g.SetSite(chk, 0, 0)
    c_ret := try g.AddImm(b0, helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, word.BoxInt32(ret_val), helios_ir.NoInputs)
    _ = try g.SetReturn(b0, c_ret)
}

TierLiveBuildO1Guard(a: &Arena, g: mut helios_ir.Graph, arity: u16, regs: u16): layout.CompileError!void {
    try TierLiveBuildGuardGraph(a, g, arity, regs, 10, 17)
}

TierLiveBuildO2Guard(a: &Arena, g: mut helios_ir.Graph, arity: u16, regs: u16): layout.CompileError!void {
    try TierLiveBuildGuardGraph(a, g, arity, regs, 20, 33)
}

TierLiveCheckDeopt(w: mut Inside, stage: mut int): bool {
    *stage = 1
    _ = w.Eval("tier-live.js",
        "'use strict'; var boxed = { v: 11 }; var side = 0; function o1Add(x) { return x + 7; } function o2Add(x) { return x + 13; } function preBroken(x) { return x + 5; } function wrapCall(fn, x) { side = side + 1; return fn(x) + boxed.v; }") else { return false }

    fn_o1 := FindGlobalJsFn(mut w.env, "o1Add") else { return false }
    fn_o2 := FindGlobalJsFn(mut w.env, "o2Add") else { return false }
    fn_pre := FindGlobalJsFn(mut w.env, "preBroken") else { return false }
    c_obj := realm.ChainCellForIntrinsic(realm.IntrinsicId.ObjectProto)
    c_arr := realm.ChainCellForIntrinsic(realm.IntrinsicId.ArrayProto)
    c_fun := realm.ChainCellForIntrinsic(realm.IntrinsicId.FunctionProto)

    *stage = 2
    idx_o1 := TierUpJsGraph(mut w.env, fn_o1, helios.PipelineMode.O1, TierLiveBuildO1Guard, c_obj) else { return false }
    *stage = 3
    idx_o2 := TierUpJsGraph(mut w.env, fn_o2, helios.PipelineMode.O2, TierLiveBuildO2Guard, c_arr) else { return false }
    idx_pre := TierUpJsGraph(mut w.env, fn_pre, helios.PipelineMode.O1, TierLiveBuildO1Guard, c_fun) else { return false }
    _ = idx_o1

    *stage = 4
    // Fast path calls passing Guard(eq).
    fast1 := w.Eval("tier-live.js", "wrapCall(o1Add, 10);") else { return false }
    fast2 := w.Eval("tier-live.js", "wrapCall(o2Add, 20);") else { return false }
    if fast1 != word.BoxInt32(28) || fast2 != word.BoxInt32(44) {
        return false
    }

    // Enable moving nursery GC + HV1 on every live Exit shim.
    if !TierSetGcPolicy(&w.env, false, true) {
        return false
    }
    col0 := runtime.CollectionCount(&w.env)

    *stage = 5
    // 1. O1 guard fail -> Exit + ExitSaveArea + nursery GC + HV1 -> ResumeInRay -> Ray (2147483647 + 7).
    ov := w.Eval("tier-live.js", "o1Add(2147483647);") else { return false }
    s1 := TierStats(&w.env) else { return false }
    *stage = 6
    if ov != word.Box(2147483654.0) || s1.exit_calls != 1 || s1.resume_calls != 1 ||
        s1.gc_collections != 1 || !s1.collect_ok || !s1.recon_ok ||
        runtime.CollectionCount(&w.env) != col0 + 1 {
        return false
    }

    *stage = 7
    // 2. O2 guard fail inside JS caller holding live nursery object `boxed`:
    // wrapCall(o2Add, 1.5) -> Exit + nursery GC + HV1 -> ResumeInRay -> 14.5 + 11 = 25.5!
    flt := w.Eval("tier-live.js", "wrapCall(o2Add, 1.5);") else { return false }
    side := w.Eval("tier-live.js", "side;") else { return false }
    bv := w.Eval("tier-live.js", "boxed.v;") else { return false }
    s2 := TierStats(&w.env) else { return false }
    *stage = 8
    if flt != word.Box(25.5) || side != word.BoxInt32(3) || bv != word.BoxInt32(11) ||
        s2.exit_calls != 2 || s2.resume_calls != 2 || s2.gc_collections != 2 ||
        !s2.collect_ok || !s2.recon_ok || runtime.CollectionCount(&w.env) != col0 + 2 {
        return false
    }

    *stage = 9
    // 3. Selective dependency invalidation: invalidate c_arr (o2Add) while c_obj (o1Add) stays valid.
    // o2Add sees DepInvalid in DependencyTest and detours directly to EnterRay without hitting Exit;
    // o1Add keeps DepValid and stays on compiled O1 fast path.
    _ = TierSetGcPolicy(&w.env, false, false)
    if !w.env.realm.InvalidateAssumption(c_arr, 1) {
        return false
    }
    if w.env.realm.ReadCodeDep(idx_o2) != protector.DepInvalid {
        return false
    }
    keep_o1 := w.Eval("tier-live.js", "o1Add(10);") else { return false }
    s3 := TierStats(&w.env) else { return false }
    if keep_o1 != word.BoxInt32(17) || s3.validate_calls != 2 {
        return false
    }
    *stage = 10
    detour_o2 := w.Eval("tier-live.js", "o2Add(29);") else { return false }
    s4 := TierStats(&w.env) else { return false }
    e_o1 := w.env.code.GetFunction(fn_o1) else { return false }
    if detour_o2 != word.BoxInt32(42) || s4.validate_calls != 2 || s4.exit_calls != 2 ||
        e_o1.Kind() != trusted.CodeKindFnHeliosO1 {
        return false
    }
    *stage = 11
    final_sum := w.Eval("tier-live.js", "o1Add(10) + o2Add(100);") else { return false }
    s5 := TierStats(&w.env) else { return false }
    if final_sum != word.BoxInt32(130) || s5.validate_calls != 2 ||
        s5.exit_calls != 2 || w.TakeException() != word.Undefined {
        return false
    }
    *stage = 12
    // 4. Pre-invalidated cell before first call: DepUnvalidated -> ValidateCode sets DepInvalid -> detour to EnterRay.
    if !w.env.realm.InvalidateAssumption(c_fun, 1) {
        return false
    }
    pre_val := w.Eval("tier-live.js", "preBroken(37);") else { return false }
    s6 := TierStats(&w.env) else { return false }
    return pre_val == word.BoxInt32(42) &&
        w.env.realm.ReadCodeDep(idx_pre) == protector.DepInvalid &&
        s6.validate_calls == 3 && s6.exit_calls == 2 &&
        w.TakeException() == word.Undefined
}

TierLiveCheckRegex(w: mut Inside, stage: mut int): bool {
    _ = stage
    parsed := regexp.Parse(w.a, "ab(\\d+)cd", "") else { return false }
    prog := regex.Compile(w.a, &parsed) else { return false }
    TierInstallRegex(mut w.env, 77, &prog, false, 0, 64) else { return false }
    parsed_empty := regexp.Parse(w.a, "a*", "") else { return false }
    prog_empty := regex.Compile(w.a, &parsed_empty) else { return false }
    TierInstallRegex(mut w.env, 78, &prog_empty, false, 0, 64) else { return false }
    if vm.CodeRegionCount() != 1 {
        return false
    }
    tok_hit := TierStageRxInput(&w.env, b"zzzab42cd!")
    tok_miss := TierStageRxInput(&w.env, b"no_match")
    tok_empty := TierStageRxInput(&w.env, b"")
    if tok_hit == 0 || tok_miss == 0 || tok_empty == 0 {
        return false
    }
    hooks := w.env.tier else { return false }
    if !hooks.CompileRegex(77) || !hooks.CompileRegex(78) || hooks.CompileRegex(999) {
        return false
    }
    if hooks.RunRegex(77, tok_hit, 0) != 3 ||
        hooks.RunRegex(77, tok_hit, 4) != -1 ||
        hooks.RunRegex(77, tok_miss, 0) != -1 ||
        hooks.RunRegex(77, tok_empty, 0) != -1 ||
        hooks.RunRegex(78, tok_empty, 0) != 0 {
        return false
    }
    hooks.OnBudget(mut *w.env.s.agent_cx, 1)
    if TierBudgetQueueLen(&w.env) != 1 {
        return false
    }
    if !TierStageWorkerJob(&w.env, 1, helios.PipelineMode.O1, 0) {
        return false
    }
    _ = hooks.WorkerStep()
    stats := TierStats(&w.env) else { return false }
    return TierWorkerJobDone(&w.env) && stats.rx_compiled == 2 &&
        stats.on_budget_calls == 1 && stats.worker_steps == 1
}

TierLiveRunChild(sys: &System, mode: str, body: TierLiveChildBody): bool {
    if !rt.IsJsJitSupported() {
        return true
    }
    if sys.args.Len() == 3 && sys.args[2] == mode {
        var st := TierLiveChildState(a: sys.arena, body: body, status: 3)
        Run(sys.arena, sys.io, TierLiveChildOptions(), mut st, TierLiveChildRoot) else { proc.Exit(2) }
        proc.Exit(st.status)
    }
    out := proc.Run(sys.arena, sys.io, &[sys.args[0], sys.args[1], mode], b"", 1 << 20) else {
        return false
    }
    if out.code != 0 {
        err_msg := str.From(out.stderr) else { "" }
        out_msg := str.From(out.stdout) else { "" }
        sys.Print("TierLive child {mode} exit {code}: {err_msg} | {out_msg}\n", (mode: mode, code: out.code, err_msg, out_msg)) else {}
    }
    return out.code == 0
}

view struct TierLiveLockdownState {
    a: &Arena
    ok: bool
}

TierLiveLockdownBody(w: mut Inside, ok: mut bool) {
    if w.env.tier.IsSome() || w.env.ray.IsNone() || TierStats(&w.env).IsSome() || vm.CodeRegionCount() != 0 {
        return
    }
    res := w.Eval("tier-live-lockdown.js", "function fLock(x) { return x + 7; } fLock(35);") else { return }
    if res != word.BoxInt32(42) || w.TakeException() != word.Undefined {
        return
    }
    fn_idx := FindGlobalJsFn(mut w.env, "fLock") else { return }
    var p_empty: [0]helios.SiteProfile = []
    var helios_refused := false
    _ = TierUpJsFn(mut w.env, fn_idx, helios.PipelineMode.O1, &p_empty, 0) else {
        helios_refused = true
        u32(0)
    }
    parsed := regexp.Parse(w.a, "abc", "") else { return }
    prog := regex.Compile(w.a, &parsed) else { return }
    var rx_refused := false
    TierInstallRegex(mut w.env, 1, &prog, false, 0, 64) else { rx_refused = true }
    *ok = helios_refused && rx_refused && w.env.tier.IsNone() && vm.CodeRegionCount() == 0 && !w.HeapLost()
}

TierLiveLockdownRoot(e: mut Engine, sc: &Scope, st: mut TierLiveLockdownState) {
    _ = sc
    before := e.LiveReservations()
    var opts := ClusterOptions.Default()
    opts.lockdown = true
    var cl := e.NewCluster(st.a, opts) else { return }
    if !cl.Lockdown() {
        cl.Close(e)
        return
    }
    var ok := false
    leak := cl.Enter(&*e, st.a, none, mut ok, TierLiveLockdownBody) else {
        cl.Close(e)
        return
    }
    cl.Close(e)
    st.ok = ok && vm.CodeRegionCount() == 0 &&
        leak.leaked_blocks == 0 && leak.leaked_bytes == 0 && e.LiveReservations() == before
}

test "TierLive lockdown keeps Env.tier absent, refuses tier-up, and leaves zero code regions" (sys: &System) {
    var st := TierLiveLockdownState(a: sys.arena, ok: false)
    Run(sys.arena, sys.io, Options.Default(), mut st, TierLiveLockdownRoot) else {
        Assert(false)
        return
    }
    Assert(st.ok)
}

test "TierLive child executes multiple distinct JS functions through Helios O1 and O2 with Validate GC and HV1" (sys: &System) {
    Assert(TierLiveRunChild(sys, TierLiveChildMultiMode, TierLiveCheckMulti))
}

test "TierLive child handles multi-function Helios O1/O2 deopt, moving nursery GC + HV1, selective DepInvalid, and Ray parity" (sys: &System) {
    Assert(TierLiveRunChild(sys, TierLiveChildDeoptMode, TierLiveCheckDeopt))
}

test "TierLive child runs live Regex JIT CompileRegex/RunRegex, OnBudget, and WorkerStep with clean teardown" (sys: &System) {
    Assert(TierLiveRunChild(sys, TierLiveChildRegexMode, TierLiveCheckRegex))
}

TierLiveCheckGlintOsr(w: mut Inside, stage: mut int): bool {
    *stage = 1
    // 1. Automatic top-level loop OSR + GlobalCell IC (`arith-int` workload).
    ar_res := w.Eval("o11-arith.js",
        "var s = 0; for (var i = 0; i < 50000; i++) { s = ((s * 3 + i) ^ (i >>> 1)) - (s | 0); } s;") else { return false }
    st1 := TierStats(&w.env) else { return false }
    *stage = 2
    if st1.glint_fns < 1 || st1.glint_entries == 0 || st1.osr_entries == 0 || st1.ic_stubs_compiled < 8 {
        return false
    }
    *stage = 3
    // 2. Automatic function tier-up + OSR + direct Glint-to-Glint `CallJs` (`call` workload).
    call_res := w.Eval("o11-call.js",
        "function addOne(a, b) { return (a + b) | 0; } var c = 0; for (var j = 0; j < 20000; j++) { c = addOne(c, 1); } c;") else { return false }
    st2 := TierStats(&w.env) else { return false }
    if call_res != word.BoxInt32(20000) || st2.glint_fns < 3 || st2.osr_entries < 2 {
        return false
    }
    *stage = 4
    // 3. CT9.4 try/catch inside compiled Glint OSR loop + exception escaping Glint.
    catch_res := w.Eval("o11-catch.js",
        "function testCatch() { var acc = 0; for (var k = 0; k < 2000; k++) { try { if (k === 1500) throw 77; acc = (acc + 1) | 0; } catch (e) { acc = (acc + e) | 0; } } return acc; } testCatch();") else { return false }
    if catch_res != word.BoxInt32(1999 + 77) {
        return false
    }
    *stage = 5
    // A single top-level loop forces a real Glint install. Falling back
    // to Ray would compute the right answer even if the iterator branch
    // or the atom relocation were unsupported.
    before := TierStats(&w.env) else { return false }
    key_sum := w.Eval("o11-enumerate.js",
        "var data = {a: 1, b: 2, c: 3}, seen = 0; for (var n = 0; n < 2000; n++) { for (var key in data) { if (key === 'b') seen += data[key]; } } seen;") else { return false }
    after := TierStats(&w.env) else { return false }
    if key_sum != word.BoxInt32(4000) || after.glint_fns <= before.glint_fns || after.osr_entries <= before.osr_entries {
        return false
    }
    *stage = 6
    // Exact Ray parity check for `arith-int` (compute reference in RayOnly mode).
    if !TierSetMode(&w.env, rt.TierMode.RayOnly) {
        return false
    }
    ar_ref := w.Eval("o11-arith-ref.js",
        "var sr = 0; for (var ir = 0; ir < 50000; ir++) { sr = ((sr * 3 + ir) ^ (ir >>> 1)) - (sr | 0); } sr;") else { return false }
    return ar_res == ar_ref && w.TakeException() == word.Undefined
}

TierLiveCheckGcStress(w: mut Inside, stage: mut int): bool {
    *stage = 1
    // Enable aggressive moving nursery GC + HV1 heap verification across live Glint + OSR frames.
    SetTestStress(w, halo.StressGcEveryN | halo.StressVerifyHeap)
    col0 := runtime.CollectionCount(&w.env)
    *stage = 2
    res := w.Eval("o11-gc-stress.js",
        "function makePair(a, b) { return { x: a, y: b }; } var total = 0; var last = null; for (var i = 0; i < 600; i++) { var p = makePair(i, i + 1); last = p; total = (total + p.x + p.y) | 0; } total + last.y;") else { return false }
    col1 := runtime.CollectionCount(&w.env)
    st := TierStats(&w.env) else { return false }
    *stage = 3
    // Sum_{i=0..599} (2*i + 1) = 600*600 = 360000; last.y = 600 -> 360600.
    return res == word.BoxInt32(360600) && col1 > col0 && st.glint_fns > 0 && st.glint_entries > 0 && w.TakeException() == word.Undefined
}

TierLiveCheckRxAndSpawn(w: mut Inside, stage: mut int): bool {
    *stage = 1
    // 1. Live `jit/rx` direct WTF-8 RegExp execution + fallback on unsupported backreference.
    r1 := w.Eval("o11-rx.js",
        "var m = /ab(\\d+)cd/.exec('zzzab42cd!'); var m2 = /(a)\\1/.exec('xxaayy'); (m && m[0] === 'ab42cd' && m[1] === '42' && m2 && m2[0] === 'aa') ? 1 : 0;") else { return false }
    st := TierStats(&w.env) else { return false }
    *stage = 2
    return r1 == word.BoxInt32(1) && st.rx_jit_runs > 0 && st.rx_compiled > 0 && w.TakeException() == word.Undefined
}

struct TierLiveSpawnState {
    a: &Arena
    code: atomic.Atomic[u32]
}

TierLiveSpawnBody(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    _ = arg
    if sess.BeginJob() {
        res := w.Eval("o11-spawn.js",
            "function inc(x) { return (x + 1) | 0; } var s = 0; for (var i = 0; i < 5000; i++) { s = inc(s); } var m = /ok(\\d+)/.exec('ok99'); (s === 5000 && m && m[1] === '99') ? 1 : 0;") else { word.BoxInt32(0) }
        st_ok := if st := TierStats(&w.env) {
            st.glint_fns > 0 && st.glint_entries > 0 && st.osr_entries > 0 && st.rx_jit_runs > 0
        } else {
            false
        }
        sess.SetResult(if res == word.BoxInt32(1) && st_ok { word.BoxInt32(1) } else { word.BoxInt32(0) })
        _ = sess.EndJob(&*w)
    }
}

TierLiveSpawnRoot(e: mut Engine, sc: &Scope, st: &TierLiveSpawnState into sc) {
    _ = sc
    var cl := e.NewCluster(st.a, ClusterOptions.Default()) else {
        st.code.Store(21, atomic.Release)
        return
    }
    ag := cl.SpawnAgent(&*e, AgentSpawnOptions.Default(), 0, TierLiveSpawnBody) else {
        cl.Close(e)
        st.code.Store(22, atomic.Release)
        return
    }
    var no_ex: ?AgentExitEntry = none
    ex_opt := ag.Wait(&*e, e.Io()) else { no_ex }
    ag.Close()
    cl.Close(e)
    if rec := ex_opt {
        if rec.result_word == word.BoxInt32(1) && vm.CodeRegionCount() == 0 {
            st.code.Store(0, atomic.Release)
        } else if vm.CodeRegionCount() != 0 {
            st.code.Store(29, atomic.Release)
        } else if word.IsInt32(rec.result_word) {
            st.code.Store(30 +% Trunc[u32](word.UnboxInt32(rec.result_word)), atomic.Release)
        } else {
            st.code.Store(25, atomic.Release)
        }
    } else {
        st.code.Store(24, atomic.Release)
    }
}

test "O11 live Tier 1 Glint + OSR + ICs automatic tier-up and Ray parity on arith-int and call" (sys: &System) {
    Assert(TierLiveRunChild(sys, TierLiveChildGlintOsrMode, TierLiveCheckGlintOsr))
}

test "O11 live Tier 1 Glint + OSR sound moving nursery GC and HV1 under StressGcEveryN" (sys: &System) {
    Assert(TierLiveRunChild(sys, TierLiveChildGcStressMode, TierLiveCheckGcStress))
}

test "O11 live Regex JIT direct WTF-8 exec with interpreter fallback on backrefs" (sys: &System) {
    Assert(TierLiveRunChild(sys, TierLiveChildRxSpawnMode, TierLiveCheckRxAndSpawn))
}

test "O11 SpawnAgent live Tier 1 Glint + OSR + Regex JIT end-to-end" (sys: &System) {
    if !rt.IsJsJitSupported() {
        return
    }
    if sys.args.Len() == 3 && sys.args[2] == "tier-live-spawn-child" {
        var st := TierLiveSpawnState(a: sys.arena, code: atomic.Atomic[u32].New(20))
        RunWithHeap[&TierLiveSpawnState](sys.arena, sys.heap, sys.io, TierLiveChildOptions(), &st, TierLiveSpawnRoot) else { proc.Exit(2) }
        proc.Exit(Cast[int](st.code.Load(atomic.Acquire)))
    }
    out := proc.Run(sys.arena, sys.io, &[sys.args[0], sys.args[1], "tier-live-spawn-child"], b"", 1 << 20) else {
        Assert(false)
        return
    }
    if out.code != 0 {
        sys.Print("Spawn child exit {code}\n", (code: out.code)) else {}
    }
    Assert(out.code == 0)
}

// Glint cannot fit this many sequential property reads in a code
// chunk. Replacing a field with a getter invalidates speculative loads.
// Rebuilding a retired Helios body on every few calls used to produce
// hundreds of copies in the same agent.
TierLiveOversize(w: mut Inside, stage: mut int): bool {
    *stage = 1
    value := w.Eval("oversized-body.js",
        "let body = ''; for (let i=0; i<225; ++i) body += 'v=(v+o.key'+(i%6)+')|0;'; const parse=Function('v','o',body+'return v;'); const item={key0:1,key1:2,key2:3,key3:4,key4:5,key5:6}; let total=0; for(let j=0;j<2550;j++){ if(j===2030) Object.defineProperty(item,'key2',{get(){return this.key1+9;}}); total=(total+parse(j,item))|0; } total;") else { return false }
    *stage = 2
    if value != word.BoxInt32(5404705) || w.TakeException() != word.Undefined { return false }
    stats := TierStats(&w.env) else { return false }
    *stage = 3
    // Allow room for the outer loops, the getter and separate OSR
    // entries. The bound must be independent of the number of calls.
    return stats.helios_fns > 0 && stats.helios_fns < 32
}

test "oversized hot functions have a bounded recompilation cost" (sys: &System) {
    Assert(TierLiveRunChild(sys, "--tier-live-oversize", TierLiveOversize))
}
