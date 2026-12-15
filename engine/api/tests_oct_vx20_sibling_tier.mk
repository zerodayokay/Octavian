// regression: every concurrently live agent of a process tiers its hot JS up to Glint/Helios. Each agent's
// `LiveTierRuntime` used to create its own `CodeInstaller` over a fresh `vm.CodeSpace`, a process-wide single claim
// (`CodeSpaceClaim`), so only the first agent to get hot could ever JIT; every other live agent failed `EnsureReady`
// and ran Ray forever (Velox's multi-worker server: one worker JIT, the rest Ray).

import oct_heap.word
import oct_jit.rt
import oct_platform.native
import std.atomic

const Vx20HotJs: str = """
    function page(n) {
        let s = 0;
        for (let i = 0; i < n; i++) s += i & 7;
        return s;
    }
    let t = 0;
    for (let k = 0; k < 4000; k++) t += page(200);
    t === 2800000 ? 1 : 0;
"""

// Agents live at once: two is the smallest count where a single-claim code space shows.
const Vx20Agents: int = 2

// A barrier gives up after this long so a broken spawn fails the test instead of hanging it.
const Vx20BarrierTimeoutNs: u64 = 20_000_000_000

// Failure codes an agent reports instead of its tiered-function count.
const Vx20BarrierTimedOut: i32 = -1
const Vx20NoTierStats: i32 = -2
const Vx20WrongResult: i32 = -3

// Both agents reach the first barrier before either runs hot code and the second before either closes, so their
// JIT states are live together.
var Vx20Before: atomic.Atomic[u32] = atomic.Atomic[u32].New(0)
var Vx20After: atomic.Atomic[u32] = atomic.Atomic[u32].New(0)

Vx20Barrier(b: &atomic.Atomic[u32]): bool {
    _ = b.FetchAdd(1, atomic.AcqRel)
    deadline := native.MonotonicNowNs() +% Vx20BarrierTimeoutNs
    for Cast[int](b.Load(atomic.Acquire)) < Vx20Agents {
        if native.MonotonicNowNs() > deadline {
            return false
        }
    }
    return true
}

// Runs `Vx20HotJs` between the barriers and reports how many functions this agent compiled (Glint plus Helios).
Vx20AgentBody(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    _ = arg
    if !Vx20Barrier(&Vx20Before) {
        sess.SetResult(word.BoxInt32(Vx20BarrierTimedOut))
        return
    }
    before := w.TierStats() else {
        sess.SetResult(word.BoxInt32(Vx20NoTierStats))
        return
    }
    v := w.Eval("vx20.js", Vx20HotJs) else { word.Undefined }
    after := w.TierStats() else {
        sess.SetResult(word.BoxInt32(Vx20NoTierStats))
        return
    }
    tiered := (after.glint_fns + after.helios_fns) - (before.glint_fns + before.helios_fns)
    live_together := Vx20Barrier(&Vx20After)
    if !live_together {
        sess.SetResult(word.BoxInt32(Vx20BarrierTimedOut))
    } else if !word.IsInt32(v) || word.UnboxInt32(v) != 1 {
        sess.SetResult(word.BoxInt32(Vx20WrongResult))
    } else {
        sess.SetResult(word.BoxInt32(Trunc[i32](tiered)))
    }
}

struct Vx20State {
    a: &Arena
    io: Io
    spawned: int
    results: [2]i32
}

RunVx20Body(e: mut Engine, sc: &Scope, st: mut Vx20State) {
    _ = sc
    Vx20Before.Store(0, atomic.Release)
    Vx20After.Store(0, atomic.Release)
    var c := e.NewCluster(st.a, ClusterOptions.Default()) else { return }
    var opts := AgentSpawnOptions.Default()
    opts.can_block = true
    first := c.SpawnAgent(&*e, opts, 0, Vx20AgentBody) else {
        c.Close(e)
        return
    }
    st.spawned = 1
    {
        second := c.SpawnAgent(&*e, opts, 1, Vx20AgentBody) else {
            _ = first.Wait(&*e, st.io) else { none }
            first.Close()
            c.Close(e)
            return
        }
        defer second.Close()
        st.spawned = Vx20Agents
        var no_ex: ?AgentExitEntry = none
        if ex := (first.Wait(&*e, st.io) else { no_ex }) {
            st.results[0] = if word.IsInt32(ex.result_word) { word.UnboxInt32(ex.result_word) } else { Vx20WrongResult }
        }
        if ex := (second.Wait(&*e, st.io) else { no_ex }) {
            st.results[1] = if word.IsInt32(ex.result_word) { word.UnboxInt32(ex.result_word) } else { Vx20WrongResult }
        }
        first.Close()
    }
    c.Close(e)
}

test "every concurrently live agent tiers its hot JS up" (sys: &System) {
    var st := Vx20State(a: sys.arena, io: sys.io, spawned: 0, results: [0, 0])
    RunWithHeap[mut Vx20State](sys.arena, sys.heap, sys.io, Options.Default(), mut st, RunVx20Body) else {
        Assert(false)
        return
    }
    sys.PrintErr("spawned={n} tiered=[{a}, {b}]\n", (n: st.spawned, a: st.results[0], b: st.results[1])) else {}
    Assert(st.spawned == Vx20Agents)
    if rt.IsJsJitSupported() {
        Assert(st.results[0] > 0)
        Assert(st.results[1] > 0)
    } else {
        Assert(st.results[0] == 0 && st.results[1] == 0)
    }
}

// ---- [B-1]: one agent closing must not strip a live sibling's OS unwind rows ----
//
// The shared installer's agents share code regions, and `std.vm.CodeRegion.UnregisterUnwind` drops every row of a
// region. A closing agent that unregistered its own chunks' rows therefore left its live siblings' JIT code in that
// region with no registered unwind data and no `FreeChunk` busy guard.

// The survivor's second workload: hot allocation, so collections walk stacks with compiled frames on them.
const Vx20SurvivorJs: str = """
    function build(n) {
        let a = [];
        for (let i = 0; i < n; i++) a.push({ v: i, s: 'x' + (i & 15) });
        let s = 0;
        for (let i = 0; i < a.length; i++) s += a[i].v & 3;
        return s;
    }
    let u = 0;
    for (let k = 0; k < 3000; k++) u += build(64);
    u === 288000 ? 1 : 0;
"""

// The survivor's third workload after the collection: fresh hot code with fresh global names (a second `let t` in the
// same global scope would be a redeclaration), so it tiers up again in the shared space.
const Vx20AgainJs: str = """
    function pageAgain(n) {
        let s = 0;
        for (let i = 0; i < n; i++) s += i & 7;
        return s;
    }
    let tAgain = 0;
    for (let k = 0; k < 4000; k++) tAgain += pageAgain(200);
    tAgain === 2800000 ? 1 : 0;
"""

// Spawn args naming each agent's role.
const Vx20CloserArg: u64 = 0
const Vx20SurvivorArg: u64 = 1

// The shared code space's first region, where both agents' first chunks land.
const Vx20ProbeRegion: int = 0

// `CollectGcKind`'s full collection.
const Vx20FullGc: u32 = 2

// Survivor failure codes beyond `Vx20BarrierTimedOut`, `Vx20NoTierStats` and `Vx20WrongResult`.
const Vx20NoUnwindRows: i32 = -4
const Vx20UnwindRowsLost: i32 = -5
const Vx20NoCollection: i32 = -6
const Vx20HeapBroken: i32 = -7
const Vx20SurvivorOk: i32 = 1

var Vx20CloseBefore: atomic.Atomic[u32] = atomic.Atomic[u32].New(0)
var Vx20CloseTiered: atomic.Atomic[u32] = atomic.Atomic[u32].New(0)
// Set by the survivor once it recorded its unwind rows, and by the host once the closer's runtime gave back its use.
var Vx20SurvivorReady: atomic.Atomic[u32] = atomic.Atomic[u32].New(0)
var Vx20CloserGone: atomic.Atomic[u32] = atomic.Atomic[u32].New(0)
// The survivor's unwind-bearing chunks in the probe region before and after the closer closed.
var Vx20RowsBefore: atomic.Atomic[u32] = atomic.Atomic[u32].New(0)
var Vx20RowsAfter: atomic.Atomic[u32] = atomic.Atomic[u32].New(0)

// Waits for `f` to be set, giving up after `Vx20BarrierTimeoutNs`.
Vx20WaitFlag(f: &atomic.Atomic[u32]): bool {
    deadline := native.MonotonicNowNs() +% Vx20BarrierTimeoutNs
    for f.Load(atomic.Acquire) == 0 {
        if native.MonotonicNowNs() > deadline {
            return false
        }
    }
    return true
}

// Tiers `Vx20HotJs` up with the other agent live, then returns the evaluated word, or `none` on a barrier timeout.
Vx20TierTogether(w: mut Inside): ?word.Value {
    if !Vx20Barrier(&Vx20CloseBefore) {
        return none
    }
    v := w.Eval("vx20_close.js", Vx20HotJs) else { word.Undefined }
    if !Vx20Barrier(&Vx20CloseTiered) {
        return none
    }
    return some(v)
}

// The survivor: records its unwind rows, waits for the closer's runtime to close, checks the rows survived, then keeps
// tiering up and collecting with compiled frames live.
Vx20SurvivorRun(w: mut Inside): i32 {
    v := Vx20TierTogether(w) else { return Vx20BarrierTimedOut }
    if !word.IsInt32(v) || word.UnboxInt32(v) != 1 {
        return Vx20WrongResult
    }
    before := rt.LiveUnwindChunksOf(&w.env, Vx20ProbeRegion) else { return Vx20NoTierStats }
    Vx20RowsBefore.Store(Trunc[u32](before.with_unwind), atomic.Release)
    Vx20SurvivorReady.Store(1, atomic.Release)
    if !Vx20WaitFlag(&Vx20CloserGone) {
        return Vx20BarrierTimedOut
    }
    after := rt.LiveUnwindChunksOf(&w.env, Vx20ProbeRegion) else { return Vx20NoTierStats }
    Vx20RowsAfter.Store(Trunc[u32](after.with_unwind), atomic.Release)
    if before.with_unwind == 0 {
        return Vx20NoUnwindRows
    }
    if after.with_unwind < before.with_unwind || after.chunks < before.chunks {
        return Vx20UnwindRowsLost
    }
    stats0 := w.TierStats() else { return Vx20NoTierStats }
    gc0 := w.CollectionCount()
    v2 := w.Eval("vx20_survivor.js", Vx20SurvivorJs) else { word.Undefined }
    w.CollectGcKind(Vx20FullGc)
    v3 := w.Eval("vx20_again.js", Vx20AgainJs) else { word.Undefined }
    if !word.IsInt32(v2) || word.UnboxInt32(v2) != 1 || !word.IsInt32(v3) || word.UnboxInt32(v3) != 1 {
        return Vx20WrongResult
    }
    stats1 := w.TierStats() else { return Vx20NoTierStats }
    if stats1.glint_fns + stats1.helios_fns <= stats0.glint_fns + stats0.helios_fns {
        return Vx20WrongResult
    }
    if w.CollectionCount() <= gc0 {
        return Vx20NoCollection
    }
    hv := w.VerifyHeap() else { 1 }
    if hv != 0 {
        return Vx20HeapBroken
    }
    last := rt.LiveUnwindChunksOf(&w.env, Vx20ProbeRegion) else { return Vx20NoTierStats }
    if last.with_unwind < before.with_unwind {
        return Vx20UnwindRowsLost
    }
    return Vx20SurvivorOk
}

Vx20CloseAgentBody(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    if arg == Vx20SurvivorArg {
        sess.SetResult(word.BoxInt32(Vx20SurvivorRun(w)))
        return
    }
    // The closer tiers up with the survivor, waits until the survivor recorded its rows, then exits and closes.
    v := Vx20TierTogether(w) else {
        sess.SetResult(word.BoxInt32(Vx20BarrierTimedOut))
        return
    }
    if !Vx20WaitFlag(&Vx20SurvivorReady) {
        sess.SetResult(word.BoxInt32(Vx20BarrierTimedOut))
    } else if !word.IsInt32(v) || word.UnboxInt32(v) != 1 {
        sess.SetResult(word.BoxInt32(Vx20WrongResult))
    } else {
        sess.SetResult(word.BoxInt32(Vx20SurvivorOk))
    }
}

struct Vx20CloseState {
    a: &Arena
    io: Io
    spawned: int
    closer: i32
    survivor: i32
    users_after_close: u32
}

RunVx20CloseBody(e: mut Engine, sc: &Scope, st: mut Vx20CloseState) {
    _ = sc
    Vx20CloseBefore.Store(0, atomic.Release)
    Vx20CloseTiered.Store(0, atomic.Release)
    Vx20SurvivorReady.Store(0, atomic.Release)
    Vx20CloserGone.Store(0, atomic.Release)
    Vx20RowsBefore.Store(0, atomic.Release)
    Vx20RowsAfter.Store(0, atomic.Release)
    var c := e.NewCluster(st.a, ClusterOptions.Default()) else { return }
    var opts := AgentSpawnOptions.Default()
    opts.can_block = true
    closer := c.SpawnAgent(&*e, opts, Vx20CloserArg, Vx20CloseAgentBody) else {
        c.Close(e)
        return
    }
    st.spawned = 1
    survivor := c.SpawnAgent(&*e, opts, Vx20SurvivorArg, Vx20CloseAgentBody) else {
        Vx20SurvivorReady.Store(1, atomic.Release)
        _ = closer.Wait(&*e, st.io) else { none }
        closer.Close()
        c.Close(e)
        return
    }
    st.spawned = Vx20Agents
    var no_ex: ?AgentExitEntry = none
    if ex := (closer.Wait(&*e, st.io) else { no_ex }) {
        st.closer = if word.IsInt32(ex.result_word) { word.UnboxInt32(ex.result_word) } else { Vx20WrongResult }
    }
    // The closer's runtime closed before its exit was posted; its use of the shared installer is gone.
    deadline := native.MonotonicNowNs() +% Vx20BarrierTimeoutNs
    for Cast[int](e.reg_host.jit_code.Users()) >= Vx20Agents && native.MonotonicNowNs() <= deadline {
        atomic.Pause()
    }
    st.users_after_close = e.reg_host.jit_code.Users()
    Vx20CloserGone.Store(1, atomic.Release)
    if ex := (survivor.Wait(&*e, st.io) else { no_ex }) {
        st.survivor = if word.IsInt32(ex.result_word) { word.UnboxInt32(ex.result_word) } else { Vx20WrongResult }
    }
    closer.Close()
    survivor.Close()
    c.Close(e)
}

test "[B-1]: a closing agent leaves its live sibling's unwind rows, tier-ups and GC stack walks intact" (sys: &System) {
    if !rt.IsJsJitSupported() {
        return
    }
    var st := Vx20CloseState(a: sys.arena, io: sys.io, spawned: 0, closer: 0, survivor: 0, users_after_close: 0)
    RunWithHeap[mut Vx20CloseState](sys.arena, sys.heap, sys.io, Options.Default(), mut st, RunVx20CloseBody) else {
        Assert(false)
        return
    }
    sys.PrintErr("[B-1]: spawned={n} closer={c} survivor={s} users_after_close={u} rows_before={rb} rows_after={ra}\n",
        (n: st.spawned, c: st.closer, s: st.survivor, u: st.users_after_close,
            rb: Vx20RowsBefore.Load(atomic.Acquire), ra: Vx20RowsAfter.Load(atomic.Acquire))) else {}
    Assert(st.spawned == Vx20Agents)
    Assert(st.closer == Vx20SurvivorOk)
    Assert(st.users_after_close == 1)
    Assert(Vx20RowsBefore.Load(atomic.Acquire) > 0)
    Assert(Vx20RowsAfter.Load(atomic.Acquire) >= Vx20RowsBefore.Load(atomic.Acquire))
    Assert(st.survivor == Vx20SurvivorOk)
}
