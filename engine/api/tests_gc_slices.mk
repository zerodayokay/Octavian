import oct_base.bits
import oct_exec.runtime
import oct_heap.barrier
import oct_heap.cx
import oct_heap.halo
import oct_heap.verify
import oct_heap.word
import std.atomic

// Medium flat Strings interleaved with dead Strings are sparse after the first mark and sweep. Mk setup performs the
// allocations and fills a normal script array before the next frame-loop safepoint can promote or collect them.
SeedSliceGraph(w: mut Inside): bool {
    if !Prints(w, SliceGraphSetup, "") {
        return false
    }
    key := Atom(mut w.env, "slice_keep") else { return false }
    var bytes: [6000]u8 = [120; 6000]
    for i in 0..480 {
        bytes[0] = 65 + Cast[u8](i % 26)
        idx := w.env.s.NewFlat(&bytes) else { return false }
        v := word.EncodeStringUnchecked(idx)
        arr := w.env.realm.GetGlobalBinding(key).val
        if word.IsSentinel(runtime.GenericSetKeyed(mut w.env, arr, word.BoxInt32(Cast[i32](i)), v, true)) {
            return false
        }
        for _ in 0..2 {
            _ = w.env.s.NewFlat(&bytes) else { return false }
        }
    }
    return true
}

// HV1's independent full-root trace also checks the live old graph's marks and line epoch after each slice.
SliceMarksOk(env: mut runtime.Env): bool {
    var a := env.scratch.Sub() else { return false }
    defer a.Free()
    var src := runtime.AgentRoots.Of(mut *env.realm, mut *env.jobs, env.ss, env.agent)
    var oi := verify.OracleInput[runtime.AgentRoots](c: env.s.c, bt: &*env.s.bt,
        layouts: halo.Layouts(shapes: env.ss.Table(), types: env.types), agent_cx: mut *env.s.agent_cx,
        vs: mut *env.vs, code_table: &*env.code, source: mut src)
    rep := verify.CheckMarked(&a, mut oi, env.cycle.Epoch()) else { return false }
    return rep.Ok()
}

// Schedule a single OS1 cycle, then record one cumulative moved-byte count from each real OS10 safepoint.
ObserveEvacuation(env: mut runtime.Env, nursery_collected: bool) {
    phase := env.cycle.Phase()
    if phase == halo.PhaseMarking {
        env.s.agent_cx.stress = env.s.agent_cx.stress & (0xFFFF_FFFF ^ halo.StressMarkingAlways)
    }
    CheckAfterCollect(env, nursery_collected)
    st := env.cycle.EvacStats()
    seen := env.out.Len() / 8
    if st.slices == Cast[u32](seen) {
        return
    }
    evacuating := (env.s.agent_cx.barrier_state & barrier.BarrierStateEvacuating) != 0
    if st.slices != Cast[u32](seen + 1) || env.s.agent_cx.vm_sp == 0 ||
        (phase != halo.PhaseEvacuating && phase != halo.PhaseSweeping) ||
        evacuating != (phase == halo.PhaseEvacuating) || !SliceMarksOk(env) {
        env.s.agent_cx.flags = env.s.agent_cx.flags | cx.FlagIntegrity
        return
    }
    var bytes: [8]u8 = [0; 8]
    _ = bits.WriteU64LE(mut bytes, 0, st.moved_bytes)
    for b in bytes {
        env.out.Push(b) else {
            env.s.agent_cx.flags = env.s.agent_cx.flags | cx.FlagIntegrity
            return
        }
    }
}

const SliceGraphSetup: str = "var slice_keep = []; function readSliceGraph(items) { for (var i = 0; i < items.length; i++) { var s = items[i]; if (s.length !== 6000 || s.charCodeAt(0) !== 65 + i % 26) return false; } return items.length === 480; }"
const SliceGraphRead: str = "readSliceGraph(slice_keep);"

OldSpaceSlicesBody(w: mut Inside, p: mut &Probe) {
    if !SeedSliceGraph(w) {
        p.That(false)
        return
    }
    w.env.after_collect = some(ObserveEvacuation)
    // The prep cycle measures current block liveness and sweeps, leaving sparse blocks in their original locations.
    w.env.cycle.SetEvacBudget(0)
    w.env.s.agent_cx.stress = w.env.s.agent_cx.stress | halo.StressMarkingAlways
    prep := w.Eval("gc-slice-prep.js", SliceGraphRead) else { word.Exc }
    if prep != word.True || w.HeapLost() || w.env.cycle.Markings() != 1 || w.env.cycle.Phase() != halo.PhaseIdle {
        p.That(false)
        return
    }
    p.That(w.env.cycle.EvacStats().slices == 0 && w.Output().Len() == 0)
    w.env.cycle.SetEvacBudget(halo.EvacBudgetBytes)
    w.env.s.agent_cx.stress = w.env.s.agent_cx.stress | halo.StressMarkingAlways
    got := w.Eval("gc-slices.js", SliceGraphRead) else { word.Exc }
    p.That(got == word.True && !w.HeapLost())
    p.That(w.env.cycle.Markings() == 2 && w.env.cycle.Phase() == halo.PhaseIdle && !w.env.cycle.FullRequested())
    st := w.env.cycle.EvacStats()
    p.That(st.slices >= 3 && st.evacuated > st.slices && st.rewritten > 0 && st.unforwarded == 0)
    samples := w.Output()
    p.That(samples.Len() == Cast[int](st.slices) * 8)
    var prev: u64 = 0
    for off in 0..samples.Len() / 8 {
        moved := bits.ReadU64LE(samples, off * 8) else {
            p.That(false)
            return
        }
        p.That(moved > prev && moved -% prev <= halo.SliceBytes)
        prev = moved
    }
    p.That(prev == st.moved_bytes)
}

// Runs in lockdown (Ray-only) so Ray loop safepoints deterministically drive every OS10 slice even when
// Helios O2 inlines `String.prototype.charCodeAt` .
EngineBodyLockdown(e: mut Engine, sc: &Scope, c: &Case into sc) {
    _ = sc
    a := c.a
    var co := ClusterOptions.Default()
    co.lockdown = true
    var cl := e.NewCluster(a, co) else {
        c.probe.That(false)
        return
    }
    var p := c.probe
    census := cl.Enter(&*e, a, some(7), mut p, c.body) else {
        c.probe.That(false)
        cl.Close(e)
        return
    }
    // relaxed; read after octavian.Run returns
    c.probe.census_blocks.Store(census.leaked_blocks, atomic.Relaxed)
    cl.Close(e)
}

RunInsideLockdownWith(sys: &System, opts: Options, body: InsideBody[&Probe]): bool {
    probe := Probe(seen: atomic.Atomic[u32].New(0), failed: atomic.Atomic[u32].New(0), census_blocks: atomic.Atomic[u64].New(99))
    c := Case(body: body, probe: &probe, a: sys.arena)
    Run[&Case](sys.arena, sys.io, opts, &c, EngineBodyLockdown) else {
        return false
    }
    // relaxed; octavian.Run joined the body
    return probe.AllHeld() && probe.census_blocks.Load(atomic.Relaxed) == 0
}

test "OS10 Env: attached Ray safepoints evacuate sparse old blocks in bounded slices while the script reads its live graph" (sys: &System) {
    Assert(RunInsideLockdownWith(sys, GcOptions(0), OldSpaceSlicesBody))
}
