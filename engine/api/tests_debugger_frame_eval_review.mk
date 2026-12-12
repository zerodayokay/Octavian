// Review gate tests for D3 (Wave 1B.3 review `B-3`, `B-4`) on `EvaluateOnCallFrameSplit`:
// - `const` bindings (frame registers and captured cells) stay immutable: assigning one throws `TypeError` and the
//   paused function still observes its original value.
// - Bindings a side-effect closure mutates during the evaluation are not overwritten by stale wrapper copies,
//   while explicit assignments in the evaluated expression are still written back.

import oct_exec.runtime
import oct_heap.halo
import oct_heap.word

const FrameEvalRevModeConstReg: u32 = 0
const FrameEvalRevModeConstCapture: u32 = 1
const FrameEvalRevModeSideEffect: u32 = 2
const FrameEvalRevModeExplicit: u32 = 3
const FrameEvalRevModeFnName: u32 = 4

view struct FrameEvalReviewHandler {
    meta: &DebugSessionMeta
    p: &O13Probe
    mode: u32
    hits: u32
}

// Evaluates `expr` on frame 0 and checks it completes with int32 `want`.
FrameEvalRevExpect(env: mut runtime.Env, h: &FrameEvalReviewHandler, sc: &Arena, expr: str, want: i32) {
    v := EvaluateOnCallFrameSplit(env, h.meta, sc, 0, expr) else {
        h.p.Check(false)
        return
    }
    h.p.Check(word.IsInt32(v) && word.UnboxInt32(v) == want)
}

// Evaluates `expr` on frame 0 and checks it throws (a JS exception, not a refused frame).
FrameEvalRevExpectThrow(env: mut runtime.Env, h: &FrameEvalReviewHandler, sc: &Arena, expr: str) {
    var threw := false
    _ = EvaluateOnCallFrameSplit(env, h.meta, sc, 0, expr) else err {
        threw = !IsEvalFrameRefused(err)
        word.Undefined
    }
    h.p.Check(threw)
}

impl DebugEnvHandler for FrameEvalReviewHandler {
    OnPauseEnv(
        mut self,
        env: mut runtime.Env,
        cluster: mut runtime.ClusterDebugState,
        agent: mut runtime.AgentDebugState,
        info: &DebugPauseInfo,
    ): DebugAction {
        _ = cluster
        _ = agent
        _ = info
        self.hits = self.hits +% 1
        var sc := self.meta.a.Sub() else {
            self.p.Check(false)
            return DebugAction.Continue
        }
        defer sc.Free()
        if self.mode == FrameEvalRevModeConstReg {
            FrameEvalRevExpect(env, &*self, &sc, "try { limit = 99; 0 } catch (e) { e instanceof TypeError ? 1 : 2 }", 1)
            FrameEvalRevExpectThrow(env, &*self, &sc, "limit = 99")
            FrameEvalRevExpect(env, &*self, &sc, "limit + 1", 11)
        } else if self.mode == FrameEvalRevModeConstCapture {
            FrameEvalRevExpect(env, &*self, &sc, "try { k = 9; 0 } catch (e) { e instanceof TypeError ? 1 : 2 }", 1)
            FrameEvalRevExpect(env, &*self, &sc, "k * 2", 10)
        } else if self.mode == FrameEvalRevModeSideEffect {
            _ = EvaluateOnCallFrameSplit(env, self.meta, &sc, 0, "inc(); inc();") else {
                self.p.Check(false)
                word.Undefined
            }
        } else if self.mode == FrameEvalRevModeFnName {
            // The write is refused (OCT: TypeError, where sloppy code would ignore it); the binding keeps the function.
            FrameEvalRevExpect(env, &*self, &sc, "try { fact = 1; 0 } catch (e) { e instanceof TypeError ? 1 : 2 }", 1)
        } else {
            FrameEvalRevExpect(env, &*self, &sc, "count = 42; count", 42)
        }
        return DebugAction.Continue
    }
}

// Runs `src` under a debugger session pausing once at its `debugger;` and checks the script returns `want`.
FrameEvalRevRun(w: mut Inside, p: &O13Probe, mode: u32, name: str, src: str, want: i32) {
    var dbg := DebuggerSession.New(w.a, 1)
    dbg.SetEnabled(true)
    rec := w.CompileScriptDebug(mut dbg, name, src) else {
        p.Check(false)
        return
    }
    var h := FrameEvalReviewHandler(meta: &dbg.meta, p: p, mode: mode, hits: 0)
    res := w.RunScriptDebugSplit(mut dbg.cluster, mut dbg.agent, false, &rec, mut h) else {
        p.Check(false)
        return
    }
    p.Check(h.hits == 1)
    p.Check(word.IsInt32(res) && word.UnboxInt32(res) == want)
}

BodyEvaluateOnCallFrameReview(w: mut Inside, p_ref: mut &O13Probe) {
    p := *p_ref
    // B-3: a frame-register `const` stays 10. (Strict frames are not exercised: strict direct `eval` does not see the
    // caller's locals at all yet — a pre-existing engine gap recorded in `.oct-notes`, failing closed with ReferenceError.)
    FrameEvalRevRun(w, p, FrameEvalRevModeConstReg, "const_reg.js", "function g() { const limit = 10; debugger; return limit; }\ng();\n", 10)
    // B-3: a `const` captured as a cell by a hoisted inner function (created before its initialization) stays 5.
    FrameEvalRevRun(
        w,
        p,
        FrameEvalRevModeConstCapture,
        "const_cap.js",
        "function outer() { const k = 5; function inner() { debugger; return k; } return inner(); }\nouter();\n",
        5,
    )
    // B-4: two closure increments during the evaluation survive (2, not wiped back to 0).
    FrameEvalRevRun(
        w,
        p,
        FrameEvalRevModeSideEffect,
        "side_effect.js",
        "function h() { let count = 0; const inc = () => { count++; }; debugger; return count; }\nh();\n",
        2,
    )
    // B-4: an explicit assignment in the evaluated expression is still written back.
    FrameEvalRevRun(
        w,
        p,
        FrameEvalRevModeExplicit,
        "explicit.js",
        "function h2() { let count = 0; const inc = () => { count++; }; debugger; return count; }\nh2();\n",
        42,
    )
    // B-3: a named function expression's own (immutable) name is never overwritten through the frame.
    FrameEvalRevRun(
        w,
        p,
        FrameEvalRevModeFnName,
        "fn_name.js",
        "const fe = function fact() { debugger; return typeof fact === 'function' ? 7 : 0; };\nfe();\n",
        7,
    )
    hv := w.VerifyHeap() else { 1 }
    p.Check(hv == 0)
}

test "review: EvaluateOnCallFrame keeps const immutable and preserves closure side effects under GC stress" (sys: &System) {
    Assert(RunO13Embed(
        sys,
        halo.StressGcEveryN | halo.StressEvacuateAll | halo.StressVerifyHeap,
        false,
        false,
        BodyEvaluateOnCallFrameReview,
    ))
}
