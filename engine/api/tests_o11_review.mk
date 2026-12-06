// Why: Glint switch handling, non-function call guards, Unicode regex snapping, OSR invalidation, agent overlays, and Helios spill GC need regression tests.
// What: tests for SwitchCompletion try/finally, SwitchInt -0/float, ({})() guard, /u//v surrogate lastIndex, OSR invalidation, agent Helios overlay, and smap_words spill GC.
// How: triggers Glint/OSR and Helios compilation inside Cluster.Enter under moving-nursery GC and HV1 checks.

import oct_exec.runtime
import oct_heap.halo
import oct_heap.trusted
import oct_heap.word
import oct_jit.helios
import oct_jit.helios_ir
import oct_jit.layout
import oct_jit.rt
import oct_object.realm

const O11ReviewB1B2B5Mode: str = "o11-review-b1-b2-b5"
const O11ReviewB3B4Mode: str = "o11-review-b3-b4"
const O11ReviewB7Mode: str = "o11-review-b7"

// SwitchCompletion, SwitchInt, non-fn call guard, and Unicode regex lastIndex under moving nursery + HV1.
O11ReviewCheckB1B2B5(w: mut Inside, stage: mut int): bool {
    *stage = 1
    // Op.SwitchCompletion in Glint/OSR must rethrow exceptions after finally (not swallow)
    // and still permit break/return overrides inside finally.
    b1a := w.Eval("o11-b1a.js", """
function testFinallyRethrow() {
    var cleaned = 0;
    var caught = 0;
    for (var i = 0; i < 600; i++) {
        try {
            try {
                if (i === 500) {
                    throw new Error("boom");
                }
            } finally {
                cleaned = cleaned + 1;
            }
        } catch (e) {
            if (e && e.message === "boom") {
                caught = caught + 1;
            }
        }
    }
    return cleaned * 10 + caught;
}
function testFinallyOverride() {
    var sum = 0;
    for (var i = 0; i < 600; i++) {
        try {
            if (i === 400) {
                throw "should-override";
            }
            sum = sum + 1;
        } finally {
            if (i === 400) {
                break;
            }
        }
    }
    return sum;
}
testFinallyRethrow() * 1000 + testFinallyOverride();
""") else { return false }
    if b1a != word.BoxInt32(6001 * 1000 + 400) {
        return false
    }

    *stage = 2
    // Op.SwitchInt in Glint/OSR must match float64-boxed integers (-0.0, 0.5 + 0.5)
    // and send non-integer floats (1.5, NaN) to default.
    b1b := w.Eval("o11-b1b.js", """
function sw(x) {
    switch (x) {
        case 0: return 10;
        case 1: return 20;
        case 2: return 30;
        default: return 99;
    }
}
var acc = 0;
var negZero = -0;
var oneF = 0.5 + 0.5;
for (var i = 0; i < 800; i++) {
    acc = (acc + sw(negZero) + sw(oneF) + sw(1.5) + sw(NaN)) | 0;
}
acc;
""") else { return false }
    // Per iteration: 10 + 20 + 99 + 99 = 228; 800 * 228 = 182400.
    if b1b != word.BoxInt32(182400) {
        return false
    }

    *stage = 3
    // Calling a 0-slot non-function object `({})()` inside hot Glint code must check
    // shape/instance_type BEFORE reading closure fields and throw TypeError cleanly.
    b2 := w.Eval("o11-b2.js", """
function callNonFn() {
    var errs = 0;
    var emptyObj = {};
    for (var i = 0; i < 800; i++) {
        try {
            emptyObj();
        } catch (e) {
            if (e instanceof TypeError) {
                errs = errs + 1;
            }
        }
    }
    return errs;
}
callNonFn();
""") else { return false }
    if b2 != word.BoxInt32(800) {
        return false
    }

    *stage = 41
    // Regex JIT in `/u` and `/v` Unicode modes must snap odd surrogate `lastIndex = 1`
    // back to the leading code point boundary with 100% parity against the Ray/interpreter regex engine!
    _ = w.Eval("o11-b5-fn.js", """
function runUnicodeOdd() {
    var s = "\\uD83D\\uDE00";
    var cases = [
        /(\\uD83D\\uDE00)/gu,
        /(.)/gu,
        /^\\uD83D\\uDE00/gu,
        /(\\uD83D\\uDE00)/gv
    ];
    var out = "";
    for (var i = 0; i < cases.length; i++) {
        var r = cases[i];
        r.lastIndex = 1;
        var m = r.exec(s);
        if (!m) {
            out += "null|";
        } else {
            var c1 = m.length > 1 ? (m[1] === s ? "S" : "?") : "-";
            out += m.index + ":" + m[0].length + ":" + m[0].charCodeAt(0) + ":" + c1 + ":" + r.lastIndex + "|";
        }
    }
    return out;
}
""") else { return false }
    // Run first in RayOnly (pure interpreter baseline), then in Default (live `jit, rx), and require exact parity.
    if !rt.LiveTierSetMode(&w.env, rt.TierMode.RayOnly) {
        return false
    }
    _ = w.Eval("o11-b5-ray.js", "var __ray_rx = runUnicodeOdd();") else { return false }
    if !rt.LiveTierSetMode(&w.env, rt.TierMode.Default) {
        return false
    }
    st_before := TierStats(&w.env) else { return false }
    *stage = 42
    b5 := w.Eval("o11-b5-jit.js", """
var __jit_rx = runUnicodeOdd();
var expected = "1:1:56832:S:2|1:1:56832:S:2|1:1:56832:-:2|1:1:56832:S:2|";
(__ray_rx === expected ? 1 : 0) + (__jit_rx === __ray_rx ? 2 : 0);
""") else { return false }
    if b5 != word.BoxInt32(3) {
        if word.IsInt32(b5) {
            *stage = 50 + Cast[int](word.UnboxInt32(b5))
        }
        return false
    }
    *stage = 43
    st := TierStats(&w.env) else { return false }
    if st.rx_jit_runs < st_before.rx_jit_runs + 4 {
        *stage = 70 + Cast[int](st.rx_jit_runs - st_before.rx_jit_runs)
        return false
    }
    return w.TakeException() == word.Undefined
}

// Builds a simple Helios O1 graph returning constant Int32(101) (used for agent overlay check).
O11BuildConst101(a: &Arena, g: mut helios_ir.Graph, arity: u16, regs: u16): layout.CompileError!void {
    _ = arity
    _ = regs
    b0 := try g.AddBlock()
    _ = try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamClosure, helios_ir.NoInputs)
    _ = try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Word64, helios_ir.ParamArgc, helios_ir.NoInputs)
    _ = try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamNewTarget, helios_ir.NoInputs)
    _ = try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamThis, helios_ir.NoInputs)
    k := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 101, helios_ir.NoInputs)
    boxed := try g.Add(b0, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [k][..])
    _ = try g.SetReturn(b0, boxed)
}

// OSR invalidation on Helios upgrade & Glint->Helios agent overlay verification:
// - Hot Glint function with OSR upgraded to Helios O1 must clear OSR slot and never throw InternalError.
// - Glint caller invoking a Glint callee with an installed agent-owned Helios overlay must route through
//   `CallGeneric` -> `LiveTierEnter` -> `entry_route_full` (preserving Win64 XMM6..15) and return overlay result `101`.
O11ReviewCheckB3B4(w: mut Inside, stage: mut int): bool {
    *stage = 1
    // Run loop to compile hotGlintLoop into Glint + OSR.
    r0 := w.Eval("o11-b3.js", """
function hotGlintLoop(n) {
    var acc = 0;
    for (var i = 0; i < n; i++) {
        acc = (acc + 1) | 0;
    }
    return acc;
}
hotGlintLoop(1000);
""") else { return false }
    if r0 != word.BoxInt32(1000) {
        return false
    }
    fn_loop := FindGlobalJsFn(mut w.env, "hotGlintLoop") else { return false }
    e_before := w.env.code.GetFunction(fn_loop) else { return false }
    if e_before.Kind() != trusted.CodeKindFnGlint {
        return false
    }
    th := w.env.tier else { return false }
    if th.OsrEntry(&*w.env.s.agent_cx, fn_loop, 0) == 0 {
        return false
    }

    *stage = 2
    // Upgrade `hotGlintLoop` from Glint to cluster Helios O1; OSR entry must immediately clear!
    c_obj := realm.ChainCellForIntrinsic(realm.IntrinsicId.ObjectProto)
    _ = TierUpJsGraph(mut w.env, fn_loop, helios.PipelineMode.O1, O11BuildConst101, c_obj) else { return false }
    e_after := w.env.code.GetFunction(fn_loop) else { return false }
    if e_after.Kind() != trusted.CodeKindFnHeliosO1 || th.OsrEntry(&*w.env.s.agent_cx, fn_loop, 0) != 0 {
        return false
    }
    r1 := w.Eval("o11-b3.js", "hotGlintLoop(1000);") else { return false }
    if r1 != word.BoxInt32(101) || w.TakeException() != word.Undefined {
        return false
    }

    *stage = 3
    // Compile both `glintOuter` and `glintInner` to Glint, then install an agent-owned Helios overlay
    // returning 101 on `glintInner`. `glintOuter`'s `EmitGlintCallDirect` must detect the non-zero overlay word
    // and route through `CallGeneric` -> `entry_route_full`, returning 101 (never calling Glint body `x + 1`).
    _ = w.Eval("o11-b4.js", "function glintInner(x) { return (x + 1) | 0; } function glintOuter(x) { return glintInner(x); }") else { return false }
    fn_in := FindGlobalJsFn(mut w.env, "glintInner") else { return false }
    fn_out := FindGlobalJsFn(mut w.env, "glintOuter") else { return false }
    _ = TierUpGlint(mut w.env, fn_in) else { return false }
    _ = TierUpGlint(mut w.env, fn_out) else { return false }
    before_ov := w.Eval("o11-b4.js", "glintOuter(7);") else { return false }
    if before_ov != word.BoxInt32(8) {
        return false
    }
    *stage = 41
    // Register agent_id for agent-owned overlay and install overlay on `glintInner`.
    if !rt.LiveTierRegisterAgent(mut w.env) {
        return false
    }
    *stage = 42
    _ = rt.LiveTierUpAgentHeliosGraph(mut w.env, fn_in, helios.PipelineMode.O1, O11BuildConst101, 0) else { return false }
    *stage = 43
    if rt.AgentOverlayRead(&*w.env.s.agent_cx, w.env.pk, fn_in) == 0 {
        return false
    }
    *stage = 44
    after_ov := w.Eval("o11-b4.js", "glintOuter(7);") else { return false }
    return after_ov == word.BoxInt32(101) && w.TakeException() == word.Undefined
}

// Builds a Helios O1 graph `(cb, keepObj) -> { CallJs(cb, this); return keepObj; }` that holds
// `keepObj` live in a real `smap_words` native spill slot across a JS call that runs moving nursery GC.
O11BuildSpillAcrossCall(a: &Arena, g: mut helios_ir.Graph, arity: u16, regs: u16): layout.CompileError!void {
    _ = a
    _ = arity
    _ = regs
    b0 := try g.AddBlock()
    p_cl := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamClosure, helios_ir.NoInputs)
    p_argc := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Word64, helios_ir.ParamArgc, helios_ir.NoInputs)
    p_nt := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamNewTarget, helios_ir.NoInputs)
    p_this := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamThis, helios_ir.NoInputs)
    p_cb := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    p_obj := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0 + 1, helios_ir.NoInputs)
    fs := try g.InternFrameState(0, 0, helios_ir.NoFrameState, helios_ir.NoReg, [p_cl, p_argc, p_nt, p_this, p_cb, p_obj][..])
    // Call `cb` (discarding its return value) while `p_obj` lives in a native spill slot across the call!
    call_id := try g.Add(b0, helios_ir.Op.CallJs, helios_ir.Rep.Tagged, [p_cb, p_this][..])
    try g.SetFrameState(call_id, fs)
    // Return `p_obj` reloaded from the live Helios native spill slot after moving nursery GC!
    _ = try g.SetReturn(b0, p_obj)
}

// Live moving-GC verification across Helios smap_words spills:
// (a) Nested Glint -> Helios Validate moving nursery GC must walk Glint (`frame_kind == 1`) + Helios cleanly (no BrokenEntryChain).
// (b) Live Helios frame spilling a nursery object across `CallJs` into real `smap_words` must survive moving nursery GC
//     at `Safepoint` with its native spill slot rewritten in place to the relocated object!
O11ReviewCheckB7(w: mut Inside, stage: mut int): bool {
    *stage = 1
    _ = w.Eval("o11-b7.js", """
function heliosLeaf(x) { return (x + 5) | 0; }
function glintCaller(x) {
    var keep = { v: x };
    var y = heliosLeaf(keep.v);
    return (y + keep.v) | 0;
}
function heliosSpiller(cb, obj) { cb(); return obj; }
function gcTrigger() {
    var keep = [];
    for (var i = 0; i < 6000; i++) {
        keep.push({ a: i, b: "churn-" + i });
    }
    return keep.length;
}
function gcTriggerStress() {
    var keep = [];
    for (var i = 0; i < 20; i++) {
        keep.push({ a: i, b: "stress-" + i });
    }
    return keep.length;
}
""") else { return false }

    fn_leaf := FindGlobalJsFn(mut w.env, "heliosLeaf") else { return false }
    fn_caller := FindGlobalJsFn(mut w.env, "glintCaller") else { return false }
    fn_spiller := FindGlobalJsFn(mut w.env, "heliosSpiller") else { return false }

    *stage = 21
    // (a) Compile `glintCaller` to Glint and `heliosLeaf` to Helios O1 with Validate moving nursery GC enabled.
    c_obj := realm.ChainCellForIntrinsic(realm.IntrinsicId.ObjectProto)
    _ = TierUpGlint(mut w.env, fn_caller) else { return false }
    *stage = 22
    _ = TierUpJsGraph(mut w.env, fn_leaf, helios.PipelineMode.O1, O11BuildConst101, c_obj) else { return false }
    *stage = 23
    if !TierSetGcPolicy(&w.env, true, false) {
        return false
    }
    *stage = 24
    col0 := runtime.CollectionCount(&w.env)
    // Calling `glintCaller(10)` enters EntryRouteGprOnly(Glint) -> CallGeneric -> EntryRoute(Helios) -> Validate GC!
    nested_res := w.Eval("o11-b7.js", "glintCaller(10);") else { return false }
    *stage = 25
    st1 := TierStats(&w.env) else { return false }
    if nested_res != word.BoxInt32(111) {
        return false
    }
    *stage = 26
    if st1.gc_collections < 1 || !st1.collect_ok || runtime.CollectionCount(&w.env) <= col0 || w.HeapLost() {
        return false
    }

    *stage = 31
    // (b) Compile `heliosSpiller` to Helios O1 holding `obj` across `CallJs(gcTrigger)` in real `smap_words`.
    _ = TierSetGcPolicy(&w.env, false, false)
    _ = TierUpJsGraph(mut w.env, fn_spiller, helios.PipelineMode.O1, O11BuildSpillAcrossCall, c_obj) else { return false }
    *stage = 32
    // Also call `heliosSpiller` from inside a Glint wrapper to stress Glint -> Helios -> EnterRay -> Ray -> Safepoint GC!
    _ = w.Eval("o11-b7.js", "function glintWrapSpill(cb, o) { return heliosSpiller(cb, o); }") else { return false }
    fn_wrap := FindGlobalJsFn(mut w.env, "glintWrapSpill") else { return false }
    _ = TierUpGlint(mut w.env, fn_wrap) else { return false }

    *stage = 33
    col1 := runtime.CollectionCount(&w.env)
    // Create a fresh nursery object, pass it ONLY as argument into Helios (not in a global), run moving GC inside `gcTrigger`,
    // and verify the object returned from Helios's real `smap_words` spill slot has its property intact & HV1 clean!
    spill_res := w.Eval("o11-b7.js", """
var moved = glintWrapSpill(gcTrigger, { tag: "alive-42", n: 42 });
moved && moved.tag === "alive-42" && moved.n === 42 ? 1 : 0;
""") else { return false }
    *stage = 34
    col2 := runtime.CollectionCount(&w.env)
    if spill_res != word.BoxInt32(1) || col2 <= col1 || w.HeapLost() || w.TakeException() != word.Undefined {
        return false
    }

    *stage = 41
    // Repeat under StressNurseryEverySafepoint to force multiple consecutive nursery evacuations while Helios frame is active!
    saved_stress := w.env.s.agent_cx.stress
    w.env.s.agent_cx.stress = saved_stress | halo.StressNurseryEverySafepoint | halo.StressVerifyHeap
    w.env.s.agent_cx.collect_due = 1
    spill_res2 := w.Eval("o11-b7.js", """
var r = heliosSpiller(gcTriggerStress, { tag: "evac-99", n: 99 });
r && r.tag === "evac-99" && r.n === 99 ? 1 : 0;
""") else {
        w.env.s.agent_cx.stress = saved_stress
        w.env.s.agent_cx.collect_due = 0
        return false
    }
    w.env.s.agent_cx.stress = saved_stress
    w.env.s.agent_cx.collect_due = 0
    *stage = 42
    return spill_res2 == word.BoxInt32(1) && runtime.CollectionCount(&w.env) >= col2 + 5 &&
        !w.HeapLost() && w.TakeException() == word.Undefined
}

test "O11 review [B-1]/[B-2]/[B-5]: SwitchCompletion try/finally, SwitchInt -0/float, non-fn call guard, Unicode odd start_pos" (sys: &System) {
    Assert(TierLiveRunChild(sys, O11ReviewB1B2B5Mode, O11ReviewCheckB1B2B5))
}

test "O11 review [B-3]/[B-4]: OSR invalidation on Helios upgrade and Glint->Helios agent-overlay XMM-safe routing" (sys: &System) {
    Assert(TierLiveRunChild(sys, O11ReviewB3B4Mode, O11ReviewCheckB3B4))
}

test "O11 review [B-7]: nested Glint->Helios moving GC and live Helios smap_words spill relocation at Safepoint" (sys: &System) {
    Assert(TierLiveRunChild(sys, O11ReviewB7Mode, O11ReviewCheckB7))
}
