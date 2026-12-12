// Why: stepping debugger actions and JIT breakpoint invalidation must pause, step, and restore tiering cleanly.
// What: tests for debugger Statement, StepInto, StepOver, StepOut, and Glint->Ray breakpoint invalidation and restoration.
// How: drives DebuggerSession via a scripted DebugEnvHandler and checks CodeTable tier transitions before and after breakpoint removal.

import oct_exec.runtime
import oct_heap.halo
import oct_heap.trusted
import oct_heap.word
import oct_jit.rt

view struct O13StepScriptHandler {
    actions: []DebugAction
    cursor: int
    paused_lines: List[u32]
    paused_fns: List[u32]
    meta: &DebugSessionMeta
}

impl DebugEnvHandler for O13StepScriptHandler {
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
        if frames.Len() > 0 {
            self.paused_lines.Push(frames.Items()[0].line) else {}
        } else {
            self.paused_lines.Push(0) else {}
        }
        self.paused_fns.Push(info.fn_index) else {}
        if self.cursor < self.actions.Len() {
            act := self.actions[self.cursor]
            self.cursor += 1
            return act
        }
        return DebugAction.Continue
    }
}

BodySteppingIntoOverOut(w: mut Inside, p_ref: mut &O13Probe) {
    p := *p_ref
    src := "function inner(x) {\n  let y = x + 1;\n  let z = y * 2;\n  return z;\n}\nfunction outer(n) {\n  debugger;\n  let a = inner(n);\n  let b = inner(a);\n  return b;\n}\nouter(5);\n"

    var dbg := DebuggerSession.New(w.a, 1)
    dbg.SetEnabled(true)
    rec := w.CompileScriptDebug(mut dbg, "step.js", src) else {
        p.Check(false)
        return
    }
    // Sequence:
    // 1. Pause at `debugger;` (line 7 in outer) -> StepOver -> lands at `let a = inner(n);` (line 8 in outer)
    // 2. At line 8 (`let a = inner(n);`) -> StepInto -> enters `inner` (line 2 in inner)
    // 3. Inside `inner` (line 2) -> StepOut -> returns to `outer` after call (line 9 `let b = inner(a);`)
    // 4. At line 9 (`let b = inner(a);`) -> StepOver -> skips `inner` completely, lands at `return b;` (line 10 in outer)
    // 5. At line 10 -> Continue -> finishes with `inner(inner(5)) = inner(12) = 26`!
    var acts: [5]DebugAction = [
        DebugAction.StepOver,
        DebugAction.StepInto,
        DebugAction.StepOut,
        DebugAction.StepOver,
        DebugAction.Continue,
    ]
    var h := O13StepScriptHandler(
        actions: &acts,
        cursor: 0,
        paused_lines: List[u32].New(w.a),
        paused_fns: List[u32].New(w.a),
        meta: &dbg.meta,
    )
    res := w.RunScriptDebugSplit(mut dbg.cluster, mut dbg.agent, false, &rec, mut h) else {
        p.Check(false)
        return
    }
    p.Check(word.IsInt32(res) && word.UnboxInt32(res) == 26)
    lines := h.paused_lines.Items()
    fns := h.paused_fns.Items()
    // Expect at least 4 distinct pauses: debugger(outer) -> line 8(outer) -> inner -> outer(after stepOut) -> outer(after stepOver).
    p.Check(lines.Len() >= 4)
    if lines.Len() >= 4 {
        // Pause 0 is in `outer` (line 7), pause 2 entered `inner` (different fn_index, lines 2..4),
        // and pause 3 stepped OUT back into `outer` (same fn_index as pause 0)!
        outer_fn := fns[0]
        p.Check(fns[2] != outer_fn)
        p.Check(lines[2] >= 2 && lines[2] <= 4)
        p.Check(fns[3] == outer_fn)
    }
    hv := w.VerifyHeap() else { 1 }
    p.Check(hv == 0)
}

test "O13 Pillar 4A: Train 101 debugger Statement + StepInto + StepOver + StepOut" (sys: &System) {
    Assert(RunO13Embed(sys, halo.StressVerifyHeap, false, false, BodySteppingIntoOverOut))
}

// ---- Test 2: JIT breakpoint invalidation (hot Glint fn -> Ray DebugCopy -> hit breakpoint -> restore) ----

view struct O13HitCounter {
    hits: u32
    last_fn: u32
}

impl DebugEnvHandler for O13HitCounter {
    OnPauseEnv(
        mut self,
        env: mut runtime.Env,
        cluster: mut runtime.ClusterDebugState,
        agent: mut runtime.AgentDebugState,
        info: &DebugPauseInfo,
    ): DebugAction {
        _ = env
        _ = cluster
        _ = agent
        self.hits = self.hits +% 1
        self.last_fn = info.fn_index
        return DebugAction.Continue
    }
}

BodyJitDebugInvalidation(w: mut Inside, p_ref: mut &O13Probe) {
    p := *p_ref
    src := "function hotAdd(a, b) {\n  let s = a + b;\n  return s * 2;\n}\nhotAdd(3, 4);\n"

    var dbg := DebuggerSession.New(w.a, 1)
    dbg.SetEnabled(true)
    rec := w.CompileScriptDebug(mut dbg, "hot.js", src) else {
        p.Check(false)
        return
    }
    // Run once to install global `hotAdd`.
    var noop := O13HitCounter(hits: 0, last_fn: 0)
    r0 := w.RunScriptDebugEnv(mut dbg, &rec, mut noop) else {
        p.Check(false)
        return
    }
    p.Check(word.IsInt32(r0) && word.UnboxInt32(r0) == 14)

    hot_fn := FindGlobalJsFn(mut w.env, "hotAdd") else {
        p.Check(false)
        return
    }

    // Tier up `hotAdd` into live Glint JIT code and verify CodeTable shows CodeKindGlint!
    _ = TierSetMode(&w.env, rt.TierMode.GlintFirst)
    _ = TierUpGlint(mut w.env, hot_fn) else {
        p.Check(false)
        return
    }
    glint_entry := w.env.code.GetFunction(hot_fn) else {
        p.Check(false)
        return
    }
    p.Check(glint_entry.Kind() == trusted.CodeKindFnGlint)

    // Set breakpoint on line 2 (`let s = a + b;`) of `hot.js` -> MUST invalidate Glint back to CodeKindRay!
    bp := w.SetBreakpointByUrl(mut dbg, "hot.js", 2, 1) else {
        p.Check(false)
        return
    }
    p.Check(bp.fn_index == hot_fn)
    after_bp := w.env.code.GetFunction(hot_fn) else {
        p.Check(false)
        return
    }
    p.Check(after_bp.Kind() == trusted.CodeKindRay)

    // Run a caller invoking `hotAdd(10, 5)` under `RunScriptDebugEnv` -> MUST hit the breakpoint inside `hotAdd`!
    call_rec := w.CompileScriptDebug(mut dbg, "call_hot.js", "hotAdd(10, 5);") else {
        p.Check(false)
        return
    }
    var counter := O13HitCounter(hits: 0, last_fn: 0)
    r1 := w.RunScriptDebugEnv(mut dbg, &call_rec, mut counter) else {
        p.Check(false)
        return
    }
    p.Check(word.IsInt32(r1) && word.UnboxInt32(r1) == 30)
    p.Check(counter.hits == 1)
    p.Check(counter.last_fn == hot_fn)

    // Remove the breakpoint -> restores tiering eligibility cleanly (can tier back up to Glint!).
    p.Check(w.RemoveBreakpoint(mut dbg, bp.id))
    _ = TierUpGlint(mut w.env, hot_fn) else {
        p.Check(false)
        return
    }
    restored := w.env.code.GetFunction(hot_fn) else {
        p.Check(false)
        return
    }
    p.Check(restored.Kind() == trusted.CodeKindFnGlint)
    hv := w.VerifyHeap() else { 1 }
    p.Check(hv == 0)
}

test "O13 Pillar 4A: L8-16 JIT breakpoint invalidation resets Glint to Ray, hits breakpoint, and restores" (sys: &System) {
    if Target.os != Os.Windows || Target.arch != Arch.X64 {
        return
    }
    Assert(RunO13Embed(sys, halo.StressVerifyHeap, false, false, BodyJitDebugInvalidation))
}

BodyDebugModule(w: mut Inside, p_ref: mut &O13Probe) {
    p := *p_ref
    var dbg := DebuggerSession.New(w.a, 1)
    dbg.SetEnabled(true)
    src := """
        export function price(x) { /* taxed */ return x + 2 }
        if (this !== undefined) throw "wrong this"
        debugger;
        globalThis.checkedSource = String(price)
        globalThis.checkedTotal = await price(40)
        """
    rec := w.PrepareDebugEntry(mut dbg, "forced.js", src, some(FsEntryId)) else {
        p.Check(false)
        return
    }
    p.Check(rec.is_module)
    p.Check(dbg.meta.ScriptFunctions(&rec).Len() >= 2)
    var h := O13HitCounter(hits: 0, last_fn: 0)
    _ = w.RunScriptDebugEnv(mut dbg, &rec, mut h) else {
        p.Check(false)
        return
    }
    p.Check(h.hits == 1)
    p.Check(h.last_fn == rec.root_fn)
    w.MicrotaskCheckpoint() else {
        p.Check(false)
        return
    }
    pending := w.ModulePending(FsEntryId) else { true }
    p.Check(!pending)
    res := w.Eval("check.js", "checkedSource.includes('/* taxed */') ? checkedTotal : 0") else {
        p.Check(false)
        return
    }
    p.Check(word.IsInt32(res) && word.UnboxInt32(res) == 42)
    hv := w.VerifyHeap() else { 1 }
    p.Check(hv == 0)
}

test "debugger runs a forced module with the original source and an async completion" (sys: &System) {
    Assert(RunO13Embed(sys, halo.StressVerifyHeap, false, false, BodyDebugModule))
}
