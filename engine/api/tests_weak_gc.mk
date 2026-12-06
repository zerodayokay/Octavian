// Why: WeakMap ephemeron chains, WeakRef, and FinalizationRegistry must converge, clear, and respect SATB under moving GC.
// What: tests for 1000-deep forward/reverse WeakMap chains, WeakMap/WeakSet/WeakRef/FinalizationRegistry under StressEvacuateAll, job lifetime, exception re-queue, and incremental marking SATB protection.
// How: runs JS microtask/GC sequences inside Cluster.Enter with StressVerifyHeap and StressEvacuateAll.

import oct_exec.runtime
import oct_heap.halo

ApiWeakChainBody(w: mut Inside, p: mut &Probe) {
    setup := "var out = ''; var fwd = new WeakMap(); var rev = new WeakMap(); var root = { tag: 0 }; var deadWr = null; (function() { var n = [root]; for (var i = 1; i <= 1000; i++) { var o = { tag: i }; n.push(o); fwd.set(n[i - 1], o); } for (var i = 1000; i >= 1; i--) { rev.set(n[i - 1], n[i]); } var d = []; for (var j = 0; j < 40; j++) { d.push({ dead: j }); } for (var j = 0; j < 39; j++) { rev.set(d[j], d[j + 1]); } deadWr = new WeakRef(d[0]); })(); Promise.resolve().then(function() { $262.gc(); for (var k = 0; k < 4; k++) {} var curF = root; for (var i = 0; i < 1000; i++) { curF = fwd.get(curF); } var curR = root; for (var i = 0; i < 1000; i++) { curR = rev.get(curR); } out = curF.tag + ':' + curR.tag + ':' + String(deadWr.deref()); });"
    p.That(Prints(w, setup, ""))
    w.MicrotaskCheckpoint() else {
        p.That(false)
        return
    }
    p.That(Prints(w, "print(out);", "1000:1000:undefined\n"))
    p.That(!w.HeapLost())
    vf := w.VerifyHeap() else {
        p.That(false)
        return
    }
    p.That(vf == 0)
}

test "WK2 API: 1000-deep WeakMap ephemeron chains (forward & reverse) converge under StressVerifyHeap" (sys: &System) {
    Assert(RunInsideWith(sys, GcOptions(0), ApiWeakChainBody))
    Assert(RunInsideWith(sys, GcOptions(halo.StressEvacuateAll), ApiWeakChainBody))
}

ApiWeakCollectionsSweepBody(w: mut Inside, p: mut &Probe) {
    p.That(Prints(w, "var liveObj = { ok: 1 }; var liveObj2 = { ok: 2 }; var wm = new WeakMap(); var ws = new WeakSet(); var cleaned = [];", ""))
    p.That(Prints(w, "var fr = new FinalizationRegistry(function(held) { cleaned.push(typeof held === 'object' ? held.id : held); });", ""))
    p.That(Prints(w, "wm.set(liveObj, { v: 11 }); wm.set(liveObj2, 22); ws.add(liveObj); ws.add(liveObj2); var liveWr = new WeakRef(liveObj); var deadWr = null;", ""))
    p.That(Prints(w, "(function() { var do1 = { x: 1 }; var do2 = { x: 2 }; var heldObj = { id: 77 }; wm.set(do1, { big: [1, 2, 3] }); wm.set(do2, { big: [4, 5, 6] }); ws.add(do1); ws.add(do2); deadWr = new WeakRef(do1); fr.register(do1, heldObj); fr.register(do2, 'obj2-held'); })();", ""))
    p.That(Prints(w, "for (var c = 0; c < 400; c++) { var tmp = { a: c, b: [c, c + 1] }; }", ""))
    // Clear KeptObjects from setup turn via MicrotaskCheckpoint, then trigger full GC and drain FR cleanup jobs!
    w.MicrotaskCheckpoint() else {
        p.That(false)
        return
    }
    p.That(Prints(w, "$262.gc(); for (var k = 0; k < 4; k++) {}", ""))
    w.MicrotaskCheckpoint() else {
        p.That(false)
        return
    }
    p.That(Prints(w, "print(wm.get(liveObj).v, wm.get(liveObj2), ws.has(liveObj), ws.has(liveObj2));", "11 22 true true\n"))
    p.That(Prints(w, "print(liveWr.deref() === liveObj, String(deadWr.deref()));", "true undefined\n"))
    p.That(Prints(w, "cleaned.sort(); print(cleaned.join(','));", "77,obj2-held\n"))
    p.That(!w.HeapLost())
    vf := w.VerifyHeap() else {
        p.That(false)
        return
    }
    p.That(vf == 0)
}

test "WK3 & WK4 API: WeakMap/WeakSet/WeakRef/FinalizationRegistry sweep cleanly under StressEvacuateAll" (sys: &System) {
    Assert(RunInsideWith(sys, GcOptions(0), ApiWeakCollectionsSweepBody))
    Assert(RunInsideWith(sys, GcOptions(halo.StressEvacuateAll), ApiWeakCollectionsSweepBody))
}

ApiKeptObjectsAndFrRequeueBody(w: mut Inside, p: mut &Probe) {
    // WK5: new WeakRef(target) keeps target alive during the same synchronous job even across $262.gc!
    p.That(Prints(w, "var wr = null; (function() { wr = new WeakRef({ v: 123 }); })(); $262.gc(); for (var k = 0; k < 4; k++) {} print(wr.deref().v);", "123\n"))

    // MicrotaskCheckpoint clears KeptObjects at job boundary; next GC collects the unreferenced target!
    w.MicrotaskCheckpoint() else {
        p.That(false)
        return
    }
    p.That(Prints(w, "$262.gc(); for (var k = 0; k < 4; k++) {} print(String(wr.deref()));", "undefined\n"))

    // WK6: throwing cleanup callback stops current DrainJobs but keeps remaining pending entries queued.
    p.That(Prints(w, "var log = []; var frErr = new FinalizationRegistry(function(h) { if (h === 'boom') { throw new Error('boom-err'); } log.push(h); }); (function() { frErr.register({}, 'boom'); frErr.register({}, 'after'); })();", ""))
    w.MicrotaskCheckpoint() else {
        p.That(false)
        return
    }
    p.That(Prints(w, "$262.gc(); for (var k = 0; k < 4; k++) {}", ""))
    var threw := false
    w.MicrotaskCheckpoint() else {
        threw = true
    }
    p.That(threw)
    _ = w.TakeException()
    w.MicrotaskCheckpoint() else {
        p.That(false)
        return
    }
    p.That(Prints(w, "print(log.join(','));", "after\n"))
    p.That(!w.HeapLost())
    vf := w.VerifyHeap() else {
        p.That(false)
        return
    }
    p.That(vf == 0)
}

test "WK5 & WK6 API: KeptObjects within-job vs cross-turn lifetime and FR cleanup exception re-queue" (sys: &System) {
    Assert(RunInsideWith(sys, GcOptions(0), ApiKeptObjectsAndFrRequeueBody))
}

ApiWeakStartMarking(w: mut Inside): bool {
    layouts := halo.Layouts(shapes: w.env.ss.Table(), types: w.env.types)
    var src := runtime.AgentRoots.Of(mut *w.env.realm, mut *w.env.jobs, w.env.ss, w.env.agent)
    var parts := halo.NurseryParts(
        c: w.env.s.c, tbl: w.env.s.tbl, pool: w.env.s.pool, bt: mut *w.env.s.bt,
        chunks: mut *w.env.s.chunks, old: mut *w.env.s.old, bctx: mut *w.env.s.bctx, agent_cx: mut *w.env.s.agent_cx,
        layouts: layouts, state: some(w.env.s.state), cycle: mut *w.env.cycle, large: mut *w.env.s.large,
    )
    var roots := halo.NurseryRoots[runtime.AgentRoots](vs: mut *w.env.vs, code_table: &*w.env.code, source: mut src, trusted_rem: mut *w.env.trusted_rem)
    return w.env.s.nursery.StartMarking(w.a, mut parts, mut roots)
}

ApiWeakFinishOldCycle(w: mut Inside): bool {
    layouts := halo.Layouts(shapes: w.env.ss.Table(), types: w.env.types)
    var src := runtime.AgentRoots.Of(mut *w.env.realm, mut *w.env.jobs, w.env.ss, w.env.agent)
    var parts := halo.NurseryParts(
        c: w.env.s.c, tbl: w.env.s.tbl, pool: w.env.s.pool, bt: mut *w.env.s.bt,
        chunks: mut *w.env.s.chunks, old: mut *w.env.s.old, bctx: mut *w.env.s.bctx, agent_cx: mut *w.env.s.agent_cx,
        layouts: layouts, state: some(w.env.s.state), cycle: mut *w.env.cycle, large: mut *w.env.s.large,
    )
    var roots := halo.NurseryRoots[runtime.AgentRoots](vs: mut *w.env.vs, code_table: &*w.env.code, source: mut src, trusted_rem: mut *w.env.trusted_rem)
    if !halo.MarkStep(mut parts, 0xFFFF_FFFF_FFFF_FFFF) || !halo.FinishMarking(mut parts) {
        return false
    }
    for _ in 0..64 {
        if parts.cycle.Phase() == halo.PhaseIdle {
            return true
        }
        _ = w.env.s.nursery.DriveOldSpace(w.a, mut parts, mut roots)
    }
    return parts.cycle.Phase() == halo.PhaseIdle
}

ApiIncrementalWeakReadBody(w: mut Inside, p: mut &Probe) {
    p.That(Prints(w, "var gotWr = null; var gotWm = null; var key = {}; var wm = new WeakMap(); var pinObj = { tag: 77 }; var wr = new WeakRef(pinObj); wm.set(key, { tag: 88 });", ""))
    var drained := true
    w.MicrotaskCheckpoint() else {
        drained = false
    }
    p.That(drained)

    // First cycle promotes wr, wm, key, {tag:77}, and {tag:88} into old space cleanly.
    p.That(ApiWeakStartMarking(mut *w))
    p.That(ApiWeakFinishOldCycle(mut *w))
    p.That(w.env.cycle.Phase() == halo.PhaseIdle)

    // Drop the strong root to {tag:77} so both old targets are weakly held only by wr and wm, then enter PhaseMarking.
    p.That(Prints(w, "pinObj = null;", ""))
    w.MicrotaskCheckpoint() else {
        drained = false
    }
    p.That(drained)
    p.That(ApiWeakStartMarking(mut *w))
    p.That(w.env.cycle.Phase() == halo.PhaseMarking)

    // WeakRef.deref and WeakMap.get(key) during active PhaseMarking must SATB-log unmarked referents even if wm.delete(key) removes the edge before FinishMarking.
    p.That(Prints(w, "gotWr = wr.deref(); gotWm = wm.get(key); wm.delete(key);", ""))
    p.That(w.env.cycle.Phase() == halo.PhaseMarking)

    p.That(ApiWeakFinishOldCycle(mut *w))
    p.That(w.env.cycle.Phase() == halo.PhaseIdle)

    p.That(Prints(w, "print(gotWr.tag, gotWm.tag, wr.deref() === gotWr, wm.has(key));", "77 88 true false\n"))
    vf := w.VerifyHeap() else {
        p.That(false)
        return
    }
    p.That(vf == 0)
}

test "WK3/WK5 regression: WeakRef.deref and WeakMap.get SATB-protect unmarked referents during incremental PhaseMarking" (sys: &System) {
    Assert(RunInsideWith(sys, GcOptions(0), ApiIncrementalWeakReadBody))
}
