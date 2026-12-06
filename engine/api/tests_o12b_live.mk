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
