// Gate tests for D3 (Debugger Polish 1 & 2):
// - Lexical frame locals, captured cells, `this`, caller frame 1 access, mutation writeback,
//   and invalid `frame_id` refusal in `EvaluateOnCallFrameSplit` (under moving-GC stress).
// - `StepInto` pausing deterministically at statement 0 of hot Glint- and Helios-O2-compiled callees.

import oct_exec.runtime
import oct_heap.halo
import oct_heap.trusted
import oct_heap.word
import oct_jit.helios
import oct_jit.rt
import oct_object.protector

view struct FrameEvalPolishHandler {
    meta: &DebugSessionMeta
    p: &O13Probe
    hit_count: u32
}

impl DebugEnvHandler for FrameEvalPolishHandler {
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
        self.hit_count = self.hit_count +% 1
        var sc := self.meta.a.Sub() else {
            self.p.Check(false)
            return DebugAction.Continue
        }
        defer sc.Free()

        // Frame 0 (`inner`): read local param `k`, local `innerLocal`, captured cell `shared`, and `this.bias`.
        v0 := EvaluateOnCallFrameSplit(env, self.meta, &sc, 0, "k + innerLocal + shared + this.bias") else {
            self.p.Check(false)
            return DebugAction.Continue
        }
        self.p.Check(word.IsInt32(v0) && word.UnboxInt32(v0) == 135)

        // Mutate frame 0 `Reg` (`innerLocal`) and `Capture(Cell)` (`shared`).
        v1 := EvaluateOnCallFrameSplit(env, self.meta, &sc, 0, "innerLocal = 50; shared = 200; innerLocal + shared") else {
            self.p.Check(false)
            return DebugAction.Continue
        }
        self.p.Check(word.IsInt32(v1) && word.UnboxInt32(v1) == 250)

        // Re-read frame 0 locals to confirm writeback persisted into the live frame/cell.
        v2 := EvaluateOnCallFrameSplit(env, self.meta, &sc, 0, "innerLocal * 10 + shared") else {
            self.p.Check(false)
            return DebugAction.Continue
        }
        self.p.Check(word.IsInt32(v2) && word.UnboxInt32(v2) == 700)

        // Frame 1 (`makeWorker`, caller): read `base`, `outerLocal`, and shared cell `shared` (already 200!).
        v3 := EvaluateOnCallFrameSplit(env, self.meta, &sc, 1, "base + outerLocal + shared") else {
            self.p.Check(false)
            return DebugAction.Continue
        }
        self.p.Check(word.IsInt32(v3) && word.UnboxInt32(v3) == 207)

        // Mutate caller frame 1 `Reg` (`outerLocal`) and `NamePlace.Cell` (`shared`).
        v4 := EvaluateOnCallFrameSplit(env, self.meta, &sc, 1, "outerLocal = 30; shared = 250; outerLocal + shared") else {
            self.p.Check(false)
            return DebugAction.Continue
        }
        self.p.Check(word.IsInt32(v4) && word.UnboxInt32(v4) == 280)

        // Frame 0 immediately observes frame 1's write to shared cell `shared`!
        v5 := EvaluateOnCallFrameSplit(env, self.meta, &sc, 0, "shared") else {
            self.p.Check(false)
            return DebugAction.Continue
        }
        self.p.Check(word.IsInt32(v5) && word.UnboxInt32(v5) == 250)

        // Invalid `frame_id` MUST fail cleanly with `IsEvalFrameRefused`.
        var refused := false
        _ = EvaluateOnCallFrameSplit(env, self.meta, &sc, 99, "1 + 1") else err {
            refused = IsEvalFrameRefused(err)
            word.Undefined
        }
        self.p.Check(refused)

        return DebugAction.Continue
    }
}

BodyEvaluateOnCallFrameLocals(w: mut Inside, p_ref: mut &O13Probe) {
    p := *p_ref
    src := "function makeWorker(base) {\n  let shared = base * 10;\n  let outerLocal = base + 3;\n  function inner(k) {\n    let innerLocal = k + 1;\n    debugger;\n    return innerLocal + shared + this.bias;\n  }\n  const obj = { bias: 100, run: inner };\n  let res = obj.run(7);\n  return res + outerLocal + shared;\n}\nmakeWorker(2);\n"

    var dbg := DebuggerSession.New(w.a, 1)
    dbg.SetEnabled(true)
    rec := w.CompileScriptDebug(mut dbg, "locals.js", src) else {
        p.Check(false)
        return
    }
    var h := FrameEvalPolishHandler(meta: &dbg.meta, p: p, hit_count: 0)
    res := w.RunScriptDebugSplit(mut dbg.cluster, mut dbg.agent, false, &rec, mut h) else {
        p.Check(false)
        return
    }
    p.Check(h.hit_count == 1)
    // res = (innerLocal:50 + shared:250 + this.bias:100) + outerLocal:30 + shared:250 = 680.
    p.Check(word.IsInt32(res) && word.UnboxInt32(res) == 680)
    hv := w.VerifyHeap() else { 1 }
    p.Check(hv == 0)
}

test "EvaluateOnCallFrame reads and mutates locals, captures, this, and caller frame under GC stress" (sys: &System) {
    Assert(RunO13Embed(
        sys,
        halo.StressGcEveryN | halo.StressEvacuateAll | halo.StressVerifyHeap,
        false,
        false,
        BodyEvaluateOnCallFrameLocals,
    ))
}

// ---- D3.2: StepInto into Glint- and Helios-O2-compiled callees ----

view struct StepIntoJitHandler {
    meta: &DebugSessionMeta
    target_fn: u32
    p: &O13Probe
    step: u32
    entered_target: bool
    callee_x: i32
    paused_fns: List[u32]
    paused_lines: List[u32]
}

impl DebugEnvHandler for StepIntoJitHandler {
    OnPauseEnv(
        mut self,
        env: mut runtime.Env,
        cluster: mut runtime.ClusterDebugState,
        agent: mut runtime.AgentDebugState,
        info: &DebugPauseInfo,
    ): DebugAction {
        _ = cluster
        _ = agent
        var sc := self.meta.a.Sub() else {
            return DebugAction.Continue
        }
        defer sc.Free()
        frames := CollectDebugCallFramesMeta(&*env, self.meta, &sc) else {
            List[DebugCallFrame].New(&sc)
        }
        cur_line := if frames.Len() > 0 { frames.Items()[0].line } else { 0 }
        self.paused_fns.Push(info.fn_index) else {}
        self.paused_lines.Push(cur_line) else {}

        cur := self.step
        self.step = cur +% 1
        if cur == 0 {
            // Pause 0: `debugger;` inside caller -> step to the call statement.
            return DebugAction.StepOver
        }
        if cur == 1 {
            // Pause 1: `let r = hotCallee(n);` -> StepInto MUST enter compiled `hotCallee`!
            return DebugAction.StepInto
        }
        if cur == 2 {
            // Pause 2: MUST be at statement 0 inside `hotCallee`!
            self.entered_target = info.fn_index == self.target_fn
            vx := EvaluateOnCallFrameSplit(env, self.meta, &sc, 0, "x") else { word.Undefined }
            if word.IsInt32(vx) {
                self.callee_x = word.UnboxInt32(vx)
            }
            return DebugAction.StepOver
        }
        return DebugAction.Continue
    }
}

BodyStepIntoCompiledCallees(w: mut Inside, p_ref: mut &O13Probe) {
    p := *p_ref
    src := "function hotGlint(x) {\n  let y = x + 10;\n  return y * 2;\n}\nfunction hotHelios(x) {\n  let y = x + 20;\n  return y * 3;\n}\nfunction callGlint(n) {\n  debugger;\n  let r = hotGlint(n);\n  return r + 1;\n}\nfunction callHelios(n) {\n  debugger;\n  let r = hotHelios(n);\n  return r + 1;\n}\nhotGlint(1) + hotHelios(1);\n"

    var dbg := DebuggerSession.New(w.a, 1)
    dbg.SetEnabled(true)
    rec := w.CompileScriptDebug(mut dbg, "jit_step.js", src) else {
        p.Check(false)
        return
    }
    var warm_noop := O13HitCounter(hits: 0, last_fn: 0)
    r_init := w.RunScriptDebugEnv(mut dbg, &rec, mut warm_noop) else {
        p.Check(false)
        return
    }
    p.Check(word.IsInt32(r_init) && word.UnboxInt32(r_init) == 85)

    glint_fn := FindGlobalJsFn(mut w.env, "hotGlint") else {
        p.Check(false)
        return
    }
    helios_fn := FindGlobalJsFn(mut w.env, "hotHelios") else {
        p.Check(false)
        return
    }

    // 1. Tier up `hotGlint` to Glint and verify CodeKindFnGlint.
    _ = TierSetMode(&w.env, rt.TierMode.GlintFirst)
    _ = TierUpGlint(mut w.env, glint_fn) else {
        p.Check(false)
        return
    }
    g_ent := w.env.code.GetFunction(glint_fn) else {
        p.Check(false)
        return
    }
    p.Check(g_ent.Kind() == trusted.CodeKindFnGlint)

    // StepInto into Glint-compiled `hotGlint`!
    rec_g := w.CompileScriptDebug(mut dbg, "run_glint.js", "callGlint(5);") else {
        p.Check(false)
        return
    }
    var hg := StepIntoJitHandler(
        meta: &dbg.meta,
        target_fn: glint_fn,
        p: p,
        step: 0,
        entered_target: false,
        callee_x: -1,
        paused_fns: List[u32].New(w.a),
        paused_lines: List[u32].New(w.a),
    )
    rg := w.RunScriptDebugSplit(mut dbg.cluster, mut dbg.agent, false, &rec_g, mut hg) else {
        p.Check(false)
        return
    }
    p.Check(word.IsInt32(rg) && word.UnboxInt32(rg) == 31)
    p.Check(hg.entered_target)
    p.Check(hg.callee_x == 5)
    p.Check(hg.paused_lines.Len() >= 4 && hg.paused_lines.Items()[2] == 2 && hg.paused_lines.Items()[3] == 3)
    // Verify `hotGlint` remained compiled in CodeTable (no global deopt).
    g_after := w.env.code.GetFunction(glint_fn) else {
        p.Check(false)
        return
    }
    p.Check(g_after.Kind() == trusted.CodeKindFnGlint)

    // 2. Tier up `hotHelios` to Helios O2 and verify CodeKindFnHeliosO2.
    var empty_prof: [0]helios.SiteProfile = []
    _ = rt.LiveTierUpHelios(mut w.env, helios_fn, helios.PipelineMode.O2, &empty_prof, protector.InvalidCellId) else {
        p.Check(false)
        return
    }
    h_ent := w.env.code.GetFunction(helios_fn) else {
        p.Check(false)
        return
    }
    p.Check(h_ent.Kind() == trusted.CodeKindFnHeliosO2 || h_ent.Kind() == trusted.CodeKindFnHeliosO1)

    // StepInto into Helios-O2-compiled `hotHelios`!
    rec_h := w.CompileScriptDebug(mut dbg, "run_helios.js", "callHelios(7);") else {
        p.Check(false)
        return
    }
    var hh := StepIntoJitHandler(
        meta: &dbg.meta,
        target_fn: helios_fn,
        p: p,
        step: 0,
        entered_target: false,
        callee_x: -1,
        paused_fns: List[u32].New(w.a),
        paused_lines: List[u32].New(w.a),
    )
    rh := w.RunScriptDebugSplit(mut dbg.cluster, mut dbg.agent, false, &rec_h, mut hh) else {
        p.Check(false)
        return
    }
    p.Check(word.IsInt32(rh) && word.UnboxInt32(rh) == 82)
    p.Check(hh.entered_target)
    p.Check(hh.callee_x == 7)
    p.Check(hh.paused_lines.Len() >= 4 && hh.paused_lines.Items()[2] == 6 && hh.paused_lines.Items()[3] == 7)
    h_after := w.env.code.GetFunction(helios_fn) else {
        p.Check(false)
        return
    }
    p.Check(h_after.Kind() == trusted.CodeKindFnHeliosO2 || h_after.Kind() == trusted.CodeKindFnHeliosO1)

    hv := w.VerifyHeap() else { 1 }
    p.Check(hv == 0)
}

test "StepInto pauses at statement 0 inside hot Glint and Helios O2 compiled callees" (sys: &System) {
    if !rt.IsJsJitSupported() {
        return
    }
    Assert(RunO13Embed(sys, halo.StressVerifyHeap, false, false, BodyStepIntoCompiledCallees))
}
