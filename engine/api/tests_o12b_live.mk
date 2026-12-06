// Why: Tier 2 Helios O1 and O2 must match Ray semantics across integer, call, array, TypedArray, float, and GC stress workloads.
// What: tests for Helios O1/O2 parity, automatic tier-up, moving nursery GC under StressNurseryEverySafepoint, megamorphic CallStub, and OSR Int32->Float64 deopt.
// How: compares RayOnly, HeliosO1Forced, HeliosO2Forced, and Default modes against identical JS kernels.

import oct_exec.runtime
import oct_heap.trusted
import oct_heap.halo
import oct_heap.word
import oct_jit.helios
import oct_jit.rt
import oct_object.protector

const O12bParityMode: str = "o12b-helios-parity"
const O12bGcStressMode: str = "o12b-helios-gc-stress"
const O12bReviewMode: str = "o12b-review-regressions"

const O12bKernelSrc: str = """
function arithIntFn(n) {
    var s = 0;
    for (var i = 0; i < n; i++) {
        s = (s + i * 3 - (i >> 1)) | 0;
    }
    return s;
}
function addPair(a, b) {
    return a + b;
}
function callLoop(n) {
    var s = 0;
    for (var i = 0; i < n; i++) {
        s = addPair(s, 1) | 0;
    }
    return s;
}
function denseArrSum(arr) {
    var s = 0;
    for (var i = 0; i < arr.length; i++) {
        arr[i] = (arr[i] + 1) | 0;
        s = (s + arr[i]) | 0;
    }
    return s;
}
function typedArrSum(ta) {
    var s = 0;
    for (var i = 0; i < ta.length; i++) {
        ta[i] = (ta[i] + 2) | 0;
        s = (s + ta[i]) | 0;
    }
    return s;
}
function floatMath(a, b) {
    var x = a * b + a / b - (a % b);
    var p = (a ** 2) + (x < 50 ? 1 : 0) + (x <= 50 ? 2 : 0) + (x === x ? 4 : 0);
    return Math.round(p * 100);
}
function allocMutate(n) {
    var acc = 0;
    for (var i = 0; i < n; i++) {
        var o = { x: i, y: i + 1 };
        o.x = o.x + o.y;
        acc = (acc + o.x) | 0;
    }
    return acc;
}
function runAllKernels() {
    var a1 = arithIntFn(2000);
    var a2 = callLoop(500);
    var dense = [1, 2, 3, 4, 5, 6, 7, 8];
    var a3 = denseArrSum(dense);
    var ta = new Int32Array(16);
    for (var k = 0; k < 16; k++) ta[k] = k;
    var a4 = typedArrSum(ta);
    var a5 = floatMath(7.5, 2.5);
    var a6 = allocMutate(80);
    return a1 + ":" + a2 + ":" + a3 + ":" + a4 + ":" + a5 + ":" + a6;
}
"""

O12bEvalStr(w: mut Inside, name: str, src: str): ?word.Value {
    v := w.Eval(name, src) else { return none }
    if w.TakeException() != word.Undefined {
        return none
    }
    return some(v)
}

O12bCheckHeliosParity(w: mut Inside, stage: mut int): bool {
    *stage = 1
    // 1. RayOnly baseline
    if !rt.LiveTierSetMode(&w.env, rt.TierMode.RayOnly) {
        return false
    }
    _ = O12bEvalStr(w, "o12b-defs-ray.js", O12bKernelSrc) else { return false }
    _ = O12bEvalStr(w, "o12b-run-ray.js", "var __ray_out = runAllKernels();") else { return false }

    // 2. HeliosO1Forced: define fresh functions so each compiles straight to Helios O1!
    *stage = 2
    if !rt.LiveTierSetMode(&w.env, rt.TierMode.HeliosO1Forced) {
        return false
    }
    st0 := TierStats(&w.env) else { return false }
    _ = O12bEvalStr(w, "o12b-defs-o1.js", O12bKernelSrc) else { return false }
    // Run twice: first call compiles functions in Helios O1, second executes natively in Helios O1!
    _ = O12bEvalStr(w, "o12b-run-o1a.js", "var __o1_warm = runAllKernels();") else { return false }
    _ = O12bEvalStr(w, "o12b-run-o1b.js", "var __o1_out = runAllKernels();") else { return false }
    st1 := TierStats(&w.env) else { return false }
    *stage = 3
    if st1.helios_fns <= st0.helios_fns || st1.validate_calls <= st0.validate_calls {
        return false
    }
    eq1 := O12bEvalStr(w, "o12b-eq-o1.js", "(__o1_warm === __ray_out && __o1_out === __ray_out) ? 1 : 0;") else { return false }
    if eq1 != word.BoxInt32(1) {
        return false
    }

    // 3. HeliosO2Forced: fresh functions + top-level arith-int OSR loop in Helios O2!
    *stage = 4
    if !rt.LiveTierSetMode(&w.env, rt.TierMode.HeliosO2Forced) {
        return false
    }
    _ = O12bEvalStr(w, "o12b-defs-o2.js", O12bKernelSrc) else { return false }
    _ = O12bEvalStr(w, "o12b-run-o2a.js", "var __o2_warm = runAllKernels();") else { return false }
    _ = O12bEvalStr(w, "o12b-run-o2b.js", "var __o2_out = runAllKernels();") else { return false }
    // Top-level arith-int OSR loop in Helios O2!
    osr_v := O12bEvalStr(w, "o12b-osr-o2.js", """
var __osr_s = 0;
for (var __osr_i = 0; __osr_i < 20000; __osr_i++) {
    __osr_s = (__osr_s + __osr_i * 3 - (__osr_i >> 1)) | 0;
}
__osr_s;
""") else { return false }
    st2 := TierStats(&w.env) else { return false }
    *stage = 5
    if st2.helios_fns <= st1.helios_fns || st2.validate_calls <= st1.validate_calls {
        return false
    }
    eq2 := O12bEvalStr(w, "o12b-eq-o2.js", "(__o2_warm === __ray_out && __o2_out === __ray_out) ? 1 : 0;") else { return false }
    if eq2 != word.BoxInt32(1) {
        return false
    }
    // Check top-level OSR loop result against RayOnly!
    *stage = 6
    if !rt.LiveTierSetMode(&w.env, rt.TierMode.RayOnly) {
        return false
    }
    ray_osr := O12bEvalStr(w, "o12b-osr-ray.js", """
var __ray_s = 0;
for (var __ray_i = 0; __ray_i < 20000; __ray_i++) {
    __ray_s = (__ray_s + __ray_i * 3 - (__ray_i >> 1)) | 0;
}
__ray_s;
""") else { return false }
    if osr_v != ray_osr {
        return false
    }

    // 4. Default mode automatic Ray -> Glint -> Helios O2 tier-up!
    *stage = 7
    if !rt.LiveTierSetMode(&w.env, rt.TierMode.Default) {
        return false
    }
    st3 := TierStats(&w.env) else { return false }
    def_v := O12bEvalStr(w, "o12b-default.js", """
function hotAdd(a, b) { return (a + b) | 0; }
var acc = 0;
for (var i = 0; i < 4000; i++) {
    acc = hotAdd(acc, i) | 0;
}
acc;
""") else { return false }
    st4 := TierStats(&w.env) else { return false }
    *stage = 8
    // `hotAdd` runs 4000 times -> 200 Ray -> Glint -> 2x1000 TierCheck refills -> Helios O2!
    if st4.helios_fns <= st3.helios_fns || st4.validate_calls <= st3.validate_calls {
        return false
    }
    return def_v == word.BoxInt32(7998000) && !w.HeapLost() && w.TakeException() == word.Undefined
}

O12bCheckHeliosGcStress(w: mut Inside, stage: mut int): bool {
    *stage = 1
    if !rt.LiveTierSetMode(&w.env, rt.TierMode.HeliosO2Forced) {
        return false
    }
    _ = O12bEvalStr(w, "o12b-gc-defs.js", """
function makeChain(n) {
    var head = { v: 0, next: null };
    var cur = head;
    for (var i = 1; i <= n; i++) {
        var node = { v: i, next: null };
        cur.next = node;
        cur = node;
    }
    var sum = 0;
    cur = head;
    while (cur !== null) {
        sum = (sum + cur.v) | 0;
        cur = cur.next;
    }
    return sum;
}
""") else { return false }
    // Warm & compile to Helios O2.
    *stage = 2
    r0 := O12bEvalStr(w, "o12b-gc-warm.js", "makeChain(30);") else { return false }
    if r0 != word.BoxInt32(465) {
        return false
    }
    st0 := TierStats(&w.env) else { return false }
    if st0.helios_fns == 0 {
        return false
    }
    // Enable Validate/Exit GC + StressNurseryEverySafepoint + StressVerifyHeap!
    *stage = 3
    if !TierSetGcPolicy(&w.env, true, true) {
        return false
    }
    saved_stress := w.env.s.agent_cx.stress
    w.env.s.agent_cx.stress = saved_stress | halo.StressNurseryEverySafepoint | halo.StressVerifyHeap
    w.env.s.agent_cx.collect_due = 1
    col_before := runtime.CollectionCount(&w.env)
    r1 := w.Eval("o12b-gc-stress.js", "makeChain(50) + makeChain(40);") else {
        w.env.s.agent_cx.stress = saved_stress
        w.env.s.agent_cx.collect_due = 0
        _ = TierSetGcPolicy(&w.env, false, false)
        return false
    }
    w.env.s.agent_cx.stress = saved_stress
    w.env.s.agent_cx.collect_due = 0
    _ = TierSetGcPolicy(&w.env, false, false)
    *stage = 4
    col_after := runtime.CollectionCount(&w.env)
    // 50*51/2 + 40*41/2 = 1275 + 820 = 2095.
    return r1 == word.BoxInt32(2095) && col_after >= col_before + 5 &&
        !w.HeapLost() && w.TakeException() == word.Undefined
}

O12bCheckReviewRegressions(w: mut Inside, stage: mut int): bool {
    *stage = 1
    // 1. Megamorphic property access (5+ distinct shapes -> `Op.CallStub`) under `HeliosO2Forced`.
    if !rt.LiveTierSetMode(&w.env, rt.TierMode.HeliosO2Forced) {
        return false
    }
    mega_v := O12bEvalStr(w, "o12b-b8-mega.js", """
function readX(o) { return o.x; }
var objs = [
    { x: 1 },
    { a: 0, x: 2 },
    { b: 0, a: 0, x: 3 },
    { c: 0, b: 0, a: 0, x: 4 },
    { d: 0, c: 0, b: 0, a: 0, x: 5 },
    { e: 0, d: 0, c: 0, b: 0, a: 0, x: 6 },
];
var sum = 0;
for (var i = 0; i < 60; i++) {
    sum = (sum + readX(objs[i % objs.length])) | 0;
}
sum;
""") else { return false }
    if mega_v != word.BoxInt32(210) {
        return false
    }

    *stage = 2
    // 2. Steady-state `floatMath` compiles cleanly under `HeliosO2Forced` with ZERO deopt storm (`exit_calls == 0`)!
    _ = O12bEvalStr(w, "o12b-b11-float-def.js", """
function steadyFloat(a, b) {
    var x = a * b + a / b - (a % b);
    return (x + 1.25) * 0.5;
}
steadyFloat(7.5, 2.5);
""") else { return false }
    // Warm up to trigger Helios O2 compile + validate (and any ledger recompile if needed).
    for _ in 0..8 {
        _ = O12bEvalStr(w, "o12b-b11-float-warm.js", "steadyFloat(7.5, 2.5);") else { return false }
    }
    st_f0 := TierStats(&w.env) else { return false }
    var flt_ok := true
    for _ in 0..20 {
        fv := O12bEvalStr(w, "o12b-b11-float-run.js", "steadyFloat(7.5, 2.5);") else { return false }
        if fv != word.Box(11.5) {
            flt_ok = false
        }
    }
    st_f1 := TierStats(&w.env) else { return false }
    *stage = 3
    if !flt_ok || st_f1.exit_calls != st_f0.exit_calls {
        return false
    }

    *stage = 4
    // 3. `Default` mode upgrades hot top-level Glint OSR loops to Helios O2 OSR, and handles
    // live top-level Script Int32-overflow OSR deopt (`CellCallee == Undefined`, non-vacuous `osr_entries > 0` & `exit_calls > 0`)!
    if !rt.LiveTierSetMode(&w.env, rt.TierMode.Default) {
        return false
    }
    st_o0 := TierStats(&w.env) else { return false }
    osr_deopt_v := O12bEvalStr(w, "o12b-b10-osr-deopt.js", """
var s = 0;
for (var i = 0; i < 50000; i++) {
    s = s + i * 3;
}
s;
""") else { return false }
    st_o1 := TierStats(&w.env) else { return false }
    *stage = 5
    if osr_deopt_v != word.Box(3749925000.0) || st_o1.helios_fns <= st_o0.helios_fns ||
        st_o1.osr_entries <= st_o0.osr_entries || st_o1.exit_calls <= st_o0.exit_calls {
        return false
    }

    st_d0 := st_o1
    dbl_v := O12bEvalStr(w, "o12b-b11-dbl.js", """
var ds = 0.5;
for (var di = 0; di < 10000; di++) ds = ds * 1.0000001 + 0.25;
ds > 0 ? 1 : 0;
""") else { return false }
    st_d1 := TierStats(&w.env) else { return false }
    *stage = 6
    if dbl_v != word.BoxInt32(1) || st_d1.helios_fns <= st_d0.helios_fns {
        return false
    }
    prop_v := O12bEvalStr(w, "o12b-b11-prop.js", """
var po = { x: 1, y: 2 }, ps = 0;
for (var pi = 0; pi < 10000; pi++) ps = (ps + po.x + po.y) | 0;
ps;
""") else { return false }
    st_d2 := TierStats(&w.env) else { return false }
    *stage = 7
    return prop_v == word.BoxInt32(30000) && st_d2.helios_fns > st_d1.helios_fns &&
        !w.HeapLost() && w.TakeException() == word.Undefined
}

test "O12B live Helios O1/O2 parity on arith-int, call, dense array, TypedArray, Float64, and automatic tier-up" (sys: &System) {
    Assert(TierLiveRunChild(sys, O12bParityMode, O12bCheckHeliosParity))
}

test "O12B live Helios O2 moving nursery GC + AllocSlow + Barrier + HV1 under StressNurseryEverySafepoint" (sys: &System) {
    Assert(TierLiveRunChild(sys, O12bGcStressMode, O12bCheckHeliosGcStress))
}

test "O12B review [B-8]/[B-10]/[B-11]: megamorphic CallStub, Helios OSR Int32->Float64 deopt, zero-exit floatMath, and Glint->Helios OSR" (sys: &System) {
    Assert(TierLiveRunChild(sys, O12bReviewMode, O12bCheckReviewRegressions))
}

O12bCheckInlineExit(w: mut Inside, stage: mut int): bool {
    *stage = 1
    empty: [0]helios.SiteProfile = []
    var dbg := DebuggerSession.New(w.a, 1)
    dbg.SetEnabled(true)
    leaf := w.CompileScriptDebug(mut dbg, "inline-add.js", "function warmAdd(a,b) {\n  return a+b;\n}\n") else { return false }
    var hits := O13HitCounter(hits: 0, last_fn: 0)
    _ = w.RunScriptDebugEnv(mut dbg, &leaf, mut hits) else { return false }
    _ = w.Eval("inline-site.js", """
function warmMul(a,b) { return a * b; }
function warmDrive(target, n, mixed) {
    var sum=0, effects=0;
    for(var i=0;i<n;i++) {
        var x = mixed && i===30 ? "2" : 1;
        effects++;
        sum=target(sum,x)|0;
    }
    return sum+effects;
}
warmDrive(warmAdd,12000,false);
""") else { return false }
    caller := FindGlobalJsFn(mut w.env, "warmDrive") else { return false }
    callee := FindGlobalJsFn(mut w.env, "warmAdd") else { return false }
    before := TierStats(&w.env) else { return false }
    *stage = 2
    _ = rt.LiveTierUpHelios(mut w.env, caller, helios.PipelineMode.O2, empty[..], protector.InvalidCellId) else { return false }
    installed := TierStats(&w.env) else { return false }
    if installed.inlined_calls <= before.inlined_calls { return false }
    *stage = 3
    if !TierSetGcPolicy(&w.env, false, true) { return false }
    // The string first reaches speculation inside the inlined add. All 60 increments must run exactly once.
    mixed := w.Eval("inline-mixed.js", "warmDrive(warmAdd,60,true);") else { return false }
    after := TierStats(&w.env) else { return false }
    if mixed != word.BoxInt32(391) || after.exit_calls <= installed.exit_calls ||
        after.gc_collections <= installed.gc_collections || after.inline_resumes <= installed.inline_resumes || !after.recon_ok { return false }
    *stage = 4
    changed := w.Eval("inline-changed.js", "warmDrive(warmMul,60,false);") else { return false }
    if changed != word.BoxInt32(60) { return false }
    *stage = 5
    bp := w.SetBreakpointByUrl(mut dbg, "inline-add.js", 2, 1) else { return false }
    if bp.fn_index != callee { return false }
    e := w.env.code.GetFunction(caller) else { return false }
    if e.Kind() != trusted.CodeKindRay { return false }
    call := w.CompileScriptDebug(mut dbg, "inline-debug.js", "warmDrive(warmAdd,3,false);") else { return false }
    value := w.RunScriptDebugEnv(mut dbg, &call, mut hits) else { return false }
    return value == word.BoxInt32(6) && hits.hits == 3 && hits.last_fn == callee &&
        w.RemoveBreakpoint(mut dbg, bp.id) && w.TakeException() == word.Undefined && !w.HeapLost()
}

test "warm leaf inlining restores pending calls under moving GC and invalidates dependent callers" (sys: &System) {
    Assert(TierLiveRunChild(sys, "warm-inline-exit", O12bCheckInlineExit))
}

V2CheckCoreOptimizations(w: mut Inside, stage: mut int): bool {
    *stage = 1
    if !rt.LiveTierSetMode(&w.env, rt.TierMode.Default) {
        return false
    }
    // 1. SlackTracker <-> RayIcCache + U1 OSR->Helios entry + NewArrayFromRun KindPackedAny hint (`prop-get-poly`).
    _ = O12bEvalStr(w, "v2-poly-def.js", """
function v2RunPoly() {
    var os = [{ x: 1 }, { y: 0, x: 2 }, { z: 0, y: 0, x: 3 }, { w: 0, z: 0, y: 0, x: 4 }];
    var s = 0;
    for (var i = 0; i < 4000; i++) {
        s = (s + os[i & 3].x) | 0;
    }
    return s;
}
""") else { return false }
    poly_fn := FindGlobalJsFn(mut w.env, "v2RunPoly") else { return false }
    st_p0 := TierStats(&w.env) else { return false }
    for _ in 0..12 {
        v := O12bEvalStr(w, "v2-poly-call.js", "v2RunPoly();") else { return false }
        if v != word.BoxInt32(10000) {
            return false
        }
    }
    st_p1 := TierStats(&w.env) else { return false }
    for _ in 0..5 {
        v := O12bEvalStr(w, "v2-poly-steady.js", "v2RunPoly();") else { return false }
        if v != word.BoxInt32(10000) {
            return false
        }
    }
    st_p2 := TierStats(&w.env) else { return false }
    *stage = 2
    // Verify `v2RunPoly` stays 4-shape polymorphic (NOT megamorphic!), enters Helios directly (`U1`),
    // and runs steady-state calls with ZERO deopts.
    var poly_site_ok := false
    for site in w.env.jobs.ray_ic.props.Items() {
        if site.fn_index == poly_fn && !site.megamorphic && site.count == 4 {
            poly_site_ok = true
            break
        }
    }
    if !poly_site_ok || st_p2.helios_entries - st_p0.helios_entries < 10 ||
        st_p2.osr_entries - st_p0.osr_entries > 4 || st_p2.exit_calls != st_p1.exit_calls {
        return false
    }

    *stage = 3
    // 2. SlackTracker call-8 monomorphic non-poisoning (`mono`, `miss`, `set`) + U1 direct Helios entry.
    _ = O12bEvalStr(w, "v2-mono-def.js", """
function v2RunMono() {
    var o = { x: 1, y: 2 };
    var s = 0;
    for (var i = 0; i < 4000; i++) s = (s + o.x + o.y) | 0;
    return s;
}
function v2RunMiss() {
    var o = { x: 1 };
    var s = 0;
    for (var i = 0; i < 4000; i++) s = (s + (o.missing === undefined ? 1 : 0)) | 0;
    return s;
}
function v2RunSet() {
    var o = { x: 0, y: 1 };
    for (var i = 0; i < 4000; i++) o.x = (o.x + o.y) | 0;
    return o.x;
}
""") else { return false }
    st_m0 := TierStats(&w.env) else { return false }
    for _ in 0..12 {
        vm := O12bEvalStr(w, "v2-mono-call.js", "v2RunMono() + v2RunMiss() + v2RunSet();") else { return false }
        if vm != word.BoxInt32(20000) {
            return false
        }
    }
    st_m1 := TierStats(&w.env) else { return false }
    for _ in 0..5 {
        vm := O12bEvalStr(w, "v2-mono-steady.js", "v2RunMono() + v2RunMiss() + v2RunSet();") else { return false }
        if vm != word.BoxInt32(20000) {
            return false
        }
    }
    st_m2 := TierStats(&w.env) else { return false }
    if st_m2.helios_entries - st_m0.helios_entries < 30 || st_m2.exit_calls != st_m1.exit_calls {
        return false
    }

    *stage = 4
    // 3. Per-slot double feedback (`arith-double`): integer loop counters stay FbInt32 while double slots stay FbDouble.
    _ = O12bEvalStr(w, "v2-dbl-def.js", """
function v2ArithDouble() {
    var s = 0.5;
    for (var i = 0; i < 4000; i++) s = s * 1.0000001 + 0.25;
    return Math.round(s * 100);
}
""") else { return false }
    st_d0 := TierStats(&w.env) else { return false }
    first_dbl := O12bEvalStr(w, "v2-dbl-0.js", "v2ArithDouble();") else { return false }
    for _ in 0..14 {
        dv := O12bEvalStr(w, "v2-dbl-n.js", "v2ArithDouble();") else { return false }
        if dv != first_dbl {
            return false
        }
    }
    st_d1 := TierStats(&w.env) else { return false }
    for _ in 0..4 {
        dv := O12bEvalStr(w, "v2-dbl-s.js", "v2ArithDouble();") else { return false }
        if dv != first_dbl {
            return false
        }
    }
    st_d2 := TierStats(&w.env) else { return false }
    if st_d2.helios_entries - st_d0.helios_entries < 10 || st_d2.exit_calls != st_d1.exit_calls {
        return false
    }

    *stage = 5
    // 4. `PropKindAddInline` `proto_cells` soundness: hot `new V2Node` compiles inline and invalidates when
    // `V2Node.prototype.a` becomes a setter.
    proto_res := O12bEvalStr(w, "v2-proto-cell.js", """
var v2SetterHits = 0;
function V2Node(a, b) {
    this.a = a;
    this.b = b;
}
function v2MakeNodes(n) {
    var acc = 0;
    for (var i = 0; i < n; i++) {
        var nd = new V2Node(i, i + 1);
        acc = (acc + nd.a + nd.b) | 0;
    }
    return acc;
}
var preSum = 0;
for (var r = 0; r < 12; r++) preSum = v2MakeNodes(500);
Object.defineProperty(V2Node.prototype, "a", {
    set: function(v) { v2SetterHits = (v2SetterHits + v) | 0; },
    get: function() { return 0; },
    configurable: true
});
var postSum = v2MakeNodes(10);
(preSum === 250000 && v2SetterHits === 45 && postSum === 55) ? 1 : 0;
""") else { return false }
    if proto_res != word.BoxInt32(1) {
        return false
    }

    *stage = 6
    // 5. `arr.length` RayIcCache read acceleration + exotic length write/truncation/non-writable invariants.
    arr_res := O12bEvalStr(w, "v2-arr-len.js", """
'use strict';
function v2ReadLen(a) {
    var s = 0;
    for (var i = 0; i < 4000; i++) s = (s + a.length) | 0;
    return s;
}
var a = [10, 20, 30, 40];
var s1 = 0;
for (var k = 0; k < 12; k++) s1 = v2ReadLen(a);
a.push(50, 60);
var s2 = v2ReadLen(a);
a.length = 2;
var s3 = v2ReadLen(a);
var tailUndef = a[2] === undefined && a[3] === undefined;
Object.defineProperty(a, "length", { writable: false });
var threw = false;
try { a.length = 0; } catch (e) { threw = e instanceof TypeError; }
(s1 === 16000 && s2 === 24000 && s3 === 8000 && tailUndef && threw && a.length === 2) ? 1 : 0;
""") else { return false }
    if arr_res != word.BoxInt32(1) {
        return false
    }

    *stage = 7
    // 6. GlobalCell deferred init (`Undefined -> Constant -> ConstantType` and `Null -> Constant(Object)`) + invalidation.
    gl_res := O12bEvalStr(w, "v2-global-cell.js", """
var v2Keep = null;
function v2StoreKeep(n) {
    var acc = 0;
    for (var i = 0; i < n; i++) {
        var o = { x: i, y: i + 1 };
        v2Keep = o;
        acc = (acc + o.x) | 0;
    }
    return acc;
}
var gk = 0;
for (var k = 0; k < 12; k++) gk = v2StoreKeep(500);
var prevX = v2Keep.x;
v2Keep = 777;
(gk === 124750 && prevX === 499 && v2Keep === 777) ? 1 : 0;
""") else { return false }
    if gl_res != word.BoxInt32(1) {
        return false
    }

    *stage = 8
    // 7. B2: `Object.create(globalThis)` must NEVER attach `PropKindAddInline` across `InstanceGlobalObject`,
    // so defining a setter or non-writable property on `globalThis` is always respected after hot Helios warmup.
    b2_res := O12bEvalStr(w, "v2-b2-global-proto.js", """
'use strict';
var v2GSetterHits = 0;
function v2SetGlobalProto(n) {
    var acc = 0;
    for (var i = 0; i < n; i++) {
        var o = Object.create(globalThis);
        o.v2GlobProp = i;
        acc = (acc + o.v2GlobProp) | 0;
    }
    return acc;
}
var preG = 0;
for (var r = 0; r < 12; r++) preG = v2SetGlobalProto(500);
Object.defineProperty(globalThis, "v2GlobProp", {
    set: function(v) { v2GSetterHits = (v2GSetterHits + v) | 0; },
    get: function() { return 0; },
    configurable: true
});
var postG = v2SetGlobalProto(10);
delete globalThis.v2GlobProp;

function v2SetGlobalRO(n) {
    var acc = 0;
    for (var i = 0; i < n; i++) {
        var o = Object.create(globalThis);
        o.v2GlobRO = i;
        acc = (acc + o.v2GlobRO) | 0;
    }
    return acc;
}
for (var r2 = 0; r2 < 12; r2++) v2SetGlobalRO(500);
Object.defineProperty(globalThis, "v2GlobRO", {
    value: 7,
    writable: false,
    configurable: true
});
var roThrew = false;
try { v2SetGlobalRO(1); } catch (e) { roThrew = e instanceof TypeError; }
delete globalThis.v2GlobRO;
(preG === 124750 && v2GSetterHits === 45 && postG === 0 && roThrew) ? 1 : 0;
""") else { return false }
    return b2_res == word.BoxInt32(1) && !w.HeapLost() && w.TakeException() == word.Undefined
}

V2CheckWidenedInlining(w: mut Inside, stage: mut int): bool {
    *stage = 1
    empty: [0]helios.SiteProfile = []
    var dbg := DebuggerSession.New(w.a, 1)
    dbg.SetEnabled(true)
    // 1. Capturing closure (`LdCell` / `StCell`) inlined + moving-GC inline deopt + debugger breakpoint invalidation.
    cap_script := w.CompileScriptDebug(mut dbg, "v2-cap-inline.js", """
function v2MakeCounter(init) {
    var c = init;
    return function(step) {
        c = c + step;
        return c;
    };
}
var v2Counter = v2MakeCounter(0);
""") else { return false }
    var hits := O13HitCounter(hits: 0, last_fn: 0)
    _ = w.RunScriptDebugEnv(mut dbg, &cap_script, mut hits) else { return false }
    _ = O12bEvalStr(w, "v2-cap-drive.js", """
function v2DriveCap(fn, n, mixed) {
    var last = 0, effects = 0;
    for (var i = 0; i < n; i++) {
        var step = (mixed && i === 25) ? "2" : 1;
        effects++;
        last = fn(step);
    }
    return last + ":" + effects;
}
v2DriveCap(v2Counter, 4000, false);
""") else { return false }
    caller := FindGlobalJsFn(mut w.env, "v2DriveCap") else { return false }
    before := TierStats(&w.env) else { return false }
    *stage = 2
    _ = rt.LiveTierUpHelios(mut w.env, caller, helios.PipelineMode.O2, empty[..], protector.InvalidCellId) else { return false }
    installed := TierStats(&w.env) else { return false }
    if installed.inlined_calls <= before.inlined_calls {
        return false
    }
    *stage = 3
    if !TierSetGcPolicy(&w.env, false, true) {
        return false
    }
    // Reset counter to 0, then trigger moving-GC inline deopt on iteration 25 inside the capturing closure!
    // Iterations 0..24 add 1 -> 25; iter 25 adds "2" -> "252"; iter 26..39 append 1 fourteen times -> "25211111111111111".
    _ = O12bEvalStr(w, "v2-cap-reset.js", "v2Counter = v2MakeCounter(0);") else { return false }
    deopt_ok := O12bEvalStr(w, "v2-cap-deopt.js", """
var res = v2DriveCap(v2Counter, 40, true);
(res === "25211111111111111:40" && v2Counter(0) === "252111111111111110") ? 1 : 0;
""") else { return false }
    after := TierStats(&w.env) else { return false }
    if deopt_ok != word.BoxInt32(1) || after.exit_calls <= installed.exit_calls ||
        after.gc_collections <= installed.gc_collections || after.inline_resumes <= installed.inline_resumes || !after.recon_ok {
        return false
    }
    *stage = 4
    // Breakpoint on line 4 (`c = c + step;`) inside capturing closure invalidates `v2DriveCap` back to Ray and fires on every call.
    if !TierSetGcPolicy(&w.env, false, false) {
        return false
    }
    _ = O12bEvalStr(w, "v2-cap-reset2.js", "v2Counter = v2MakeCounter(0);") else { return false }
    bp := w.SetBreakpointByUrl(mut dbg, "v2-cap-inline.js", 4, 1) else { return false }
    ent := w.env.code.GetFunction(caller) else { return false }
    if ent.Kind() != trusted.CodeKindRay {
        return false
    }
    dbg_call := w.CompileScriptDebug(mut dbg, "v2-cap-dbg-call.js", "v2DriveCap(v2Counter, 3, false);") else { return false }
    _ = w.RunScriptDebugEnv(mut dbg, &dbg_call, mut hits) else { return false }
    if hits.hits != 3 || hits.last_fn != bp.fn_index || !w.RemoveBreakpoint(mut dbg, bp.id) {
        return false
    }

    *stage = 5
    // 2. Glint call-target sampling + 2-way polymorphic inlining (`v2PolyA` / `v2PolyB`).
    st_i0 := TierStats(&w.env) else { return false }
    poly_in_res := O12bEvalStr(w, "v2-poly-inline.js", """
function v2PolyA(x) { return (x + 3) | 0; }
function v2PolyB(x) { return (x + 5) | 0; }
function v2DrivePoly(fns) {
    var s = 0;
    for (var i = 0; i < 6000; i++) {
        var f = fns[i & 1];
        s = (s + f(i & 7)) | 0;
    }
    return s;
}
var fns = [v2PolyA, v2PolyB];
var out = 0;
for (var k = 0; k < 6; k++) out = v2DrivePoly(fns);
out;
""") else { return false }
    st_i1 := TierStats(&w.env) else { return false }
    // Sum of (i&7) over 6000 iters = 750*(0+1+2+3+4+5+6+7) = 21000; + 3000*3 + 3000*5 = 45000.
    return poly_in_res == word.BoxInt32(45000) && st_i1.inlined_calls > st_i0.inlined_calls &&
        w.TakeException() == word.Undefined && !w.HeapLost()
}

test "V2 runtime tiering: SlackTracker IC, U1 OSR->Helios entry, per-slot double, proto_cells, arr.length, GlobalCell" (sys: &System) {
    Assert(TierLiveRunChild(sys, "v2-core-opts", V2CheckCoreOptimizations))
}

test "V2 widened inlining: capturing closures (LdCell/StCell), moving-GC deopt, debugger invalidation, and 2-way poly" (sys: &System) {
    Assert(TierLiveRunChild(sys, "v2-widened-inline", V2CheckWidenedInlining))
}
