// at tier-up Helios folds an `LdModuleVar` of an initialized module-owned
// `const` primitive into the value word it read, so the fold must belong to the one module instance whose binding it
// read. Every case below evaluates one module source text as several instances, each with values computed at its own
// evaluation (a `globalThis` seed), and requires every instance's hot functions to return their own values in Ray,
// Glint and forced Helios O2, also when a later instance runs after an earlier one's functions tiered up:
// - two specifiers in one agent;
// - two agents of one cluster running identical evaluation sequences (so their function indices coincide), agent B
//   evaluating after agent A tiered up and A checking its own instances again after B;
// - `LUMA` bytecode-cache boot: `ScriptEvaluationWithCache` (one compile, two cache hits) and one `CompileToLuma`
//   envelope loaded twice;
// - module top-level `using`: the disposable object is never folded and is disposed exactly once per instance, after
//   its module body ran; a `using` holding `null` or `undefined` chosen per evaluation reads exact.
// Each instance's loop also calls the previous instance's `hot`, and `twice` calls `hot`, so a cross-instance call and
// an inlining candidate run hot too.

import oct_exec.runtime
import oct_heap.word
import oct_jit.rt
import oct_platform.native
import std.atomic

// One module instance: per-evaluation `const`s of every foldable kind (int32, double, boolean, `null`/`undefined`).
const Vx27iModuleSrc: str = """
export const K = globalThis.__vx27i_seed;
const D = K + 0.25;
const B = (K & 1) === 1;
const Z = B ? null : undefined;
export function hot() { return K; }
function hotD() { return D; }
function hotB() { return B; }
function hotZ() { return Z; }
function twice() { return hot() + hot(); }
const prev = globalThis.__vx27i_prev;
let bad = 0;
for (let i = 0; i < 3000; i++) {
    const s = globalThis.__vx27i_seed;
    const odd = (s & 1) === 1;
    if (hot() !== s || hotD() !== s + 0.25 || hotB() !== odd || hotZ() !== (odd ? null : undefined) || twice() !== s + s) bad++;
    if (prev && prev.hot() !== prev.seed) bad++;
}
const rec = { bad, seed: globalThis.__vx27i_seed, hot, hotD, hotB, hotZ, twice };
globalThis.__vx27i_prev = rec;
globalThis.__vx27i.push(rec);
"""

const Vx27iResetSrc: str = "globalThis.__vx27i = []; globalThis.__vx27i_prev = undefined; 1"

// Calls every recorded instance's hot functions again from one shared call site and returns the sum of their seeds
// (a missing or duplicated instance changes it), or a negative code.
const Vx27iVerifySrc: str = """
(function () {
    const all = globalThis.__vx27i;
    let sum = 0;
    for (const r of all) {
        if (r.bad !== 0) return -1;
        const s = r.seed;
        const odd = (s & 1) === 1;
        for (let i = 0; i < 3000; i++) {
            if (r.hot() !== s || r.hotD() !== s + 0.25 || r.hotB() !== odd || r.hotZ() !== (odd ? null : undefined) || r.twice() !== s + s) return -2;
        }
        sum += s;
    }
    return sum;
})()
"""

// One module instance with top-level `using` bindings: a disposable object and a per-evaluation `null`/`undefined`.
const Vx27uModuleSrc: str = """
const S = globalThis.__vx27u_seed;
using R = { tag: S, alive: true, [Symbol.dispose]() { this.alive = false; globalThis.__vx27u_disposed++; } };
using Z = (S & 1) === 1 ? null : undefined;
function res() { return R; }
function tag() { return R.tag; }
function zed() { return Z; }
const obj = res();
let bad = 0;
for (let i = 0; i < 3000; i++) {
    const s = globalThis.__vx27u_seed;
    if (res() !== obj || tag() !== s || !res().alive || zed() !== ((s & 1) === 1 ? null : undefined)) bad++;
}
if (globalThis.__vx27u_disposed !== globalThis.__vx27u.length) bad += 1000000;
globalThis.__vx27u.push({ bad, seed: globalThis.__vx27u_seed, res, tag, zed, obj });
"""

const Vx27uResetSrc: str = "globalThis.__vx27u = []; globalThis.__vx27u_disposed = 0; 1"

// After every instance's module body completed: each disposed exactly once, its binding still the (disposed) object.
const Vx27uVerifySrc: str = """
(function () {
    const all = globalThis.__vx27u;
    if (globalThis.__vx27u_disposed !== all.length) return -1;
    let sum = 0;
    for (const r of all) {
        if (r.bad !== 0) return -2;
        if (r.obj.alive !== false) return -3;
        const s = r.seed;
        const z = (s & 1) === 1 ? null : undefined;
        for (let i = 0; i < 3000; i++) {
            if (r.res() !== r.obj || r.tag() !== s || r.zed() !== z) return -4;
        }
        sum += s;
    }
    return sum;
})()
"""

// Tier modes by index; spawned agents receive the index in their spawn argument.
const Vx27iModeRay: int = 0
const Vx27iModeGlint: int = 1
const Vx27iModeHelios: int = 2
const Vx27iModeCount: int = 3

// Seeds: `base + mode * Vx27iModeStride + role * Vx27iRoleStride + instance`. Consecutive instances alternate parity,
// so their boolean and `null`/`undefined` constants differ too.
const Vx27iSpecSeedBase: i32 = 1001
const Vx27iUsingSeedBase: i32 = 2001
const Vx27iLumaSeedBase: i32 = 3001
const Vx27iAgentSeedBase: i32 = 5001
const Vx27iModeStride: i32 = 100
const Vx27iRoleStride: i32 = 10

// Instances per agent in the specifier and agent cases; the LUMA case's split between cache and envelope loads.
const Vx27iPairInstances: int = 2
const Vx27iCacheInstances: int = 3
const Vx27iEnvelopeInstances: int = 2
const Vx27iCacheMisses: u64 = 1

// Helios-compiled functions each instance must add under forced Helios O2, so its folds were really emitted:
// `Vx27iModuleSrc` has five hot functions (`hot`, `hotD`, `hotB`, `hotZ`, `twice`), `Vx27uModuleSrc` three (`res`,
// `tag`, `zed`); the bounds leave one out.
const Vx27iMinHeliosPerInstance: int = 4
const Vx27uMinHeliosPerInstance: int = 2

// What `Vx27iVerifyIn` answers when the verify script did not produce an int32.
const Vx27iEvalFailed: i32 = -100
const Vx27iNotInt: i32 = -101

// Agent roles and their spawn argument `mode * Vx27iRoles + role`.
const Vx27iRoleA: u64 = 0
const Vx27iRoleB: u64 = 1
const Vx27iRoles: u64 = 2

// Agent results.
const Vx27iAgentOk: i32 = 1
const Vx27iTimedOut: i32 = -200
const Vx27iSetupFailed: i32 = -201
const Vx27iNoHelios: i32 = -202

// A wait gives up after this long so a broken spawn fails the test instead of hanging it.
const Vx27iWaitTimeoutNs: u64 = 20_000_000_000

// Agent A sets `Vx27iAReady` once its instances tiered up; agent B sets `Vx27iBDone` once it checked its own.
var Vx27iAReady: atomic.Atomic[u32] = atomic.Atomic[u32].New(0)
var Vx27iBDone: atomic.Atomic[u32] = atomic.Atomic[u32].New(0)

// Helios-compiled function counts gained in the forced Helios O2 runs (diagnostics).
var Vx27iSpecHeliosGain: atomic.Atomic[u32] = atomic.Atomic[u32].New(0)
var Vx27iLumaHeliosGain: atomic.Atomic[u32] = atomic.Atomic[u32].New(0)
var Vx27uHeliosGain: atomic.Atomic[u32] = atomic.Atomic[u32].New(0)

Vx27iModeOf(idx: int): rt.TierMode {
    if idx == Vx27iModeRay {
        return rt.TierMode.RayOnly
    }
    if idx == Vx27iModeGlint {
        return rt.TierMode.GlintFirst
    }
    return rt.TierMode.HeliosO2Forced
}

// Whether this host can run tier mode `idx` (Ray always can).
Vx27iModeRuns(idx: int): bool {
    return idx == Vx27iModeRay || rt.IsJsJitSupported()
}

Vx27iSeed(base: i32, mode_idx: int, role: u64, instance: int): i32 {
    return base + Trunc[i32](mode_idx) * Vx27iModeStride + Trunc[i32](role) * Vx27iRoleStride + Trunc[i32](instance)
}

// The sum of `n` consecutive seeds from `first`.
Vx27iSeedSum(first: i32, n: int): i32 {
    var sum: i32 = 0
    for i in 0..n {
        sum += first + Trunc[i32](i)
    }
    return sum
}

Vx27iHeliosFns(w: &Inside): int {
    if st := w.TierStats() {
        return st.helios_fns
    }
    return 0
}

// Evaluates `src` (a reset script) and says whether it completed.
Vx27iRun(w: mut Inside, src: str): bool {
    v := w.Eval("vx27i_reset.js", src) else { return false }
    return word.IsInt32(v)
}

Vx27iVerifyIn(w: mut Inside, src: str): i32 {
    v := w.Eval("vx27i_verify.js", src) else { return Vx27iEvalFailed }
    if !word.IsInt32(v) {
        return Vx27iNotInt
    }
    return word.UnboxInt32(v)
}

Vx27iSetSeed(w: mut Inside, name: str, seed: i32): bool {
    w.SetGlobal(name, word.BoxInt32(seed)) else { return false }
    return true
}

// Evaluates one instance of `Vx27iModuleSrc` from source under specifier `name`.
Vx27iEvalSource(w: mut Inside, name: str, seed: i32): bool {
    if !Vx27iSetSeed(w, "__vx27i_seed", seed) {
        return false
    }
    _ = w.EvalModule(name, Vx27iModuleSrc) else { return false }
    return true
}

// Loads one instance of `Vx27iModuleSrc` from a `CompileToLuma` envelope.
Vx27iLoadEnvelope(w: mut Inside, luma: []u8, seed: i32): bool {
    if !Vx27iSetSeed(w, "__vx27i_seed", seed) {
        return false
    }
    _ = w.LoadLumaModule("vx27i_envelope.mjs", luma) else { return false }
    return true
}

// ---- 1a: two specifiers in one agent ----

Vx27iSpecMode(w: mut Inside, p: mut &Probe, mode_idx: int, first: str, second: str) {
    if !Vx27iModeRuns(mode_idx) {
        return
    }
    p.That(TierSetMode(&w.env, Vx27iModeOf(mode_idx)))
    p.That(Vx27iRun(w, Vx27iResetSrc))
    before := Vx27iHeliosFns(&*w)
    s0 := Vx27iSeed(Vx27iSpecSeedBase, mode_idx, Vx27iRoleA, 0)
    p.That(Vx27iEvalSource(w, first, s0))
    p.That(Vx27iEvalSource(w, second, s0 + 1))
    p.That(Vx27iVerifyIn(w, Vx27iVerifySrc) == Vx27iSeedSum(s0, Vx27iPairInstances))
    if mode_idx == Vx27iModeHelios {
        gain := Vx27iHeliosFns(&*w) - before
        Vx27iSpecHeliosGain.Store(Trunc[u32](gain), atomic.Release)
        p.That(gain >= Vx27iPairInstances * Vx27iMinHeliosPerInstance)
    }
}

Vx27iSpecBody(w: mut Inside, p: mut &Probe) {
    Vx27iSpecMode(w, p, Vx27iModeRay, "vx27i_ray_a.mjs", "vx27i_ray_b.mjs")
    Vx27iSpecMode(w, p, Vx27iModeGlint, "vx27i_glint_a.mjs", "vx27i_glint_b.mjs")
    Vx27iSpecMode(w, p, Vx27iModeHelios, "vx27i_helios_a.mjs", "vx27i_helios_b.mjs")
    hv := w.VerifyHeap() else { 1 }
    p.That(hv == 0)
}

test "instances: one module source under two specifiers reads each instance's own per-evaluation consts in every tier" (sys: &System) {
    Assert(RunInside(sys, Vx27iSpecBody))
    sys.PrintErr("instances: helios_gain={g}\n", (g: Vx27iSpecHeliosGain.Load(atomic.Acquire))) else {}
}

// ---- 3: LUMA bytecode-cache boot ----

Vx27iLumaMode(w: mut Inside, p: mut &Probe, mode_idx: int) {
    if !Vx27iModeRuns(mode_idx) {
        return
    }
    p.That(TierSetMode(&w.env, Vx27iModeOf(mode_idx)))
    p.That(Vx27iRun(w, Vx27iResetSrc))
    before := Vx27iHeliosFns(&*w)
    s0 := Vx27iSeed(Vx27iLumaSeedBase, mode_idx, Vx27iRoleA, 0)
    // The first evaluation compiles and writes the cache entry; the later ones boot from it.
    var store := runtime.MemoryBytecodeCache.New(w.a)
    build := runtime.DefaultCacheBuildId()
    for i in 0..Vx27iCacheInstances {
        p.That(Vx27iSetSeed(w, "__vx27i_seed", s0 + Trunc[i32](i)))
        _ = runtime.ScriptEvaluationWithCache(mut w.env, &w.code, w.a, "vx27i_cache.mjs", Vx27iModuleSrc, mut store, &build) else {
            p.That(false)
            return
        }
    }
    p.That(store.misses == Vx27iCacheMisses && store.stores == Vx27iCacheMisses)
    p.That(store.hits == Cast[u64](Vx27iCacheInstances) - Vx27iCacheMisses)
    luma := CompileToLuma(w.a, "vx27i_envelope.mjs", Vx27iModuleSrc, true, JsxOptions.Default()) else {
        p.That(false)
        return
    }
    for i in 0..Vx27iEnvelopeInstances {
        p.That(Vx27iLoadEnvelope(w, luma, s0 + Trunc[i32](Vx27iCacheInstances + i)))
    }
    total := Vx27iCacheInstances + Vx27iEnvelopeInstances
    p.That(Vx27iVerifyIn(w, Vx27iVerifySrc) == Vx27iSeedSum(s0, total))
    if mode_idx == Vx27iModeHelios {
        gain := Vx27iHeliosFns(&*w) - before
        Vx27iLumaHeliosGain.Store(Trunc[u32](gain), atomic.Release)
        p.That(gain >= total * Vx27iMinHeliosPerInstance)
    }
}

Vx27iLumaBody(w: mut Inside, p: mut &Probe) {
    Vx27iLumaMode(w, p, Vx27iModeRay)
    Vx27iLumaMode(w, p, Vx27iModeGlint)
    Vx27iLumaMode(w, p, Vx27iModeHelios)
    hv := w.VerifyHeap() else { 1 }
    p.That(hv == 0)
}

test "instances: modules booted from the LUMA bytecode cache read the current evaluation's consts in every tier" (sys: &System) {
    Assert(RunInside(sys, Vx27iLumaBody))
    sys.PrintErr("LUMA instances: helios_gain={g}\n", (g: Vx27iLumaHeliosGain.Load(atomic.Acquire))) else {}
}

// ---- 2: module top-level `using` ----

Vx27uMode(w: mut Inside, p: mut &Probe, mode_idx: int, first: str, second: str) {
    if !Vx27iModeRuns(mode_idx) {
        return
    }
    p.That(TierSetMode(&w.env, Vx27iModeOf(mode_idx)))
    p.That(Vx27iRun(w, Vx27uResetSrc))
    before := Vx27iHeliosFns(&*w)
    s0 := Vx27iSeed(Vx27iUsingSeedBase, mode_idx, Vx27iRoleA, 0)
    p.That(Vx27iSetSeed(w, "__vx27u_seed", s0))
    _ = w.EvalModule(first, Vx27uModuleSrc) else {
        p.That(false)
        return
    }
    p.That(Vx27iSetSeed(w, "__vx27u_seed", s0 + 1))
    _ = w.EvalModule(second, Vx27uModuleSrc) else {
        p.That(false)
        return
    }
    p.That(Vx27iVerifyIn(w, Vx27uVerifySrc) == Vx27iSeedSum(s0, Vx27iPairInstances))
    if mode_idx == Vx27iModeHelios {
        gain := Vx27iHeliosFns(&*w) - before
        Vx27uHeliosGain.Store(Trunc[u32](gain), atomic.Release)
        p.That(gain >= Vx27iPairInstances * Vx27uMinHeliosPerInstance)
    }
}

Vx27uBody(w: mut Inside, p: mut &Probe) {
    Vx27uMode(w, p, Vx27iModeRay, "vx27u_ray_a.mjs", "vx27u_ray_b.mjs")
    Vx27uMode(w, p, Vx27iModeGlint, "vx27u_glint_a.mjs", "vx27u_glint_b.mjs")
    Vx27uMode(w, p, Vx27iModeHelios, "vx27u_helios_a.mjs", "vx27u_helios_b.mjs")
    hv := w.VerifyHeap() else { 1 }
    p.That(hv == 0)
}

test "instances: module top-level using bindings are never folded wrong and are disposed once per instance in every tier" (sys: &System) {
    Assert(RunInside(sys, Vx27uBody))
    sys.PrintErr("using instances: helios_gain={g}\n", (g: Vx27uHeliosGain.Load(atomic.Acquire))) else {}
}

// ---- 1b: two agents of one cluster ----

// Waits for `f` to be set, giving up after `Vx27iWaitTimeoutNs`.
Vx27iWaitFlag(f: &atomic.Atomic[u32]): bool {
    deadline := native.MonotonicNowNs() +% Vx27iWaitTimeoutNs
    for f.Load(atomic.Acquire) == 0 {
        if native.MonotonicNowNs() > deadline {
            return false
        }
    }
    return true
}

// Both agents run this same sequence (one source evaluation, one envelope load), so their function indices coincide.
Vx27iAgentInstances(w: mut Inside, mode_idx: int, s0: i32): i32 {
    if !TierSetMode(&w.env, Vx27iModeOf(mode_idx)) || !Vx27iRun(w, Vx27iResetSrc) {
        return Vx27iSetupFailed
    }
    before := Vx27iHeliosFns(&*w)
    if !Vx27iEvalSource(w, "vx27i_agent.mjs", s0) {
        return Vx27iSetupFailed
    }
    luma := CompileToLuma(w.a, "vx27i_agent_envelope.mjs", Vx27iModuleSrc, true, JsxOptions.Default()) else {
        return Vx27iSetupFailed
    }
    if !Vx27iLoadEnvelope(w, luma, s0 + 1) {
        return Vx27iSetupFailed
    }
    got := Vx27iVerifyIn(w, Vx27iVerifySrc)
    if got != Vx27iSeedSum(s0, Vx27iPairInstances) {
        return got
    }
    if mode_idx == Vx27iModeHelios && Vx27iHeliosFns(&*w) - before < Vx27iPairInstances * Vx27iMinHeliosPerInstance {
        return Vx27iNoHelios
    }
    return Vx27iAgentOk
}

Vx27iAgentRun(w: mut Inside, arg: u64): i32 {
    mode_idx := Cast[int](arg / Vx27iRoles)
    role := arg % Vx27iRoles
    s0 := Vx27iSeed(Vx27iAgentSeedBase, mode_idx, role, 0)
    if role == Vx27iRoleB {
        if !Vx27iWaitFlag(&Vx27iAReady) {
            Vx27iBDone.Store(1, atomic.Release)
            return Vx27iTimedOut
        }
        code := Vx27iAgentInstances(w, mode_idx, s0)
        Vx27iBDone.Store(1, atomic.Release)
        return code
    }
    code := Vx27iAgentInstances(w, mode_idx, s0)
    Vx27iAReady.Store(1, atomic.Release)
    if code != Vx27iAgentOk {
        return code
    }
    if !Vx27iWaitFlag(&Vx27iBDone) {
        return Vx27iTimedOut
    }
    // B evaluated the same source and tiered up its own instances meanwhile; A's still read A's values.
    got := Vx27iVerifyIn(w, Vx27iVerifySrc)
    return if got == Vx27iSeedSum(s0, Vx27iPairInstances) { Vx27iAgentOk } else { got }
}

Vx27iAgentBody(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    sess.SetResult(word.BoxInt32(Vx27iAgentRun(w, arg)))
}

struct Vx27iAgentState {
    a: &Arena
    io: Io
    // Modes whose two agents both reported `Vx27iAgentOk`.
    passed: int
    // Bit `arg` set for every failing agent; the first failing agent's spawn argument and result.
    fail_mask: u64
    fail_arg: u64
    fail_code: i32
}

Vx27iAgentState.Record(mut self, arg: u64, ex: ?AgentExitEntry): bool {
    var code := Vx27iSetupFailed
    if e := ex {
        if word.IsInt32(e.result_word) {
            code = word.UnboxInt32(e.result_word)
        }
    }
    if code != Vx27iAgentOk {
        self.fail_mask = self.fail_mask | (u64(1) << arg)
        if self.fail_code == Vx27iAgentOk {
            self.fail_arg = arg
            self.fail_code = code
        }
    }
    return code == Vx27iAgentOk
}

RunVx27iAgentsBody(e: mut Engine, sc: &Scope, st: mut Vx27iAgentState) {
    _ = sc
    var c := e.NewCluster(st.a, ClusterOptions.Default()) else { return }
    var opts := AgentSpawnOptions.Default()
    opts.can_block = true
    for m in 0..Vx27iModeCount {
        if !Vx27iModeRuns(m) {
            continue
        }
        Vx27iAReady.Store(0, atomic.Release)
        Vx27iBDone.Store(0, atomic.Release)
        arg_a := Cast[u64](m) * Vx27iRoles + Vx27iRoleA
        arg_b := Cast[u64](m) * Vx27iRoles + Vx27iRoleB
        first := c.SpawnAgent(&*e, opts, arg_a, Vx27iAgentBody) else { break }
        second := c.SpawnAgent(&*e, opts, arg_b, Vx27iAgentBody) else {
            Vx27iBDone.Store(1, atomic.Release)
            _ = first.Wait(&*e, st.io) else { none }
            first.Close()
            break
        }
        var no_ex: ?AgentExitEntry = none
        ex_a := first.Wait(&*e, st.io) else { no_ex }
        ex_b := second.Wait(&*e, st.io) else { no_ex }
        ok_a := st.Record(arg_a, ex_a)
        ok_b := st.Record(arg_b, ex_b)
        first.Close()
        second.Close()
        if ok_a && ok_b {
            st.passed += 1
        }
    }
    c.Close(e)
}

test "instances: two agents evaluating one module source each read their own per-evaluation consts in every tier" (sys: &System) {
    var st := Vx27iAgentState(a: sys.arena, io: sys.io, passed: 0, fail_mask: 0, fail_arg: 0, fail_code: Vx27iAgentOk)
    RunWithHeap[mut Vx27iAgentState](sys.arena, sys.heap, sys.io, Options.Default(), mut st, RunVx27iAgentsBody) else {
        Assert(false)
        return
    }
    var want := 0
    for m in 0..Vx27iModeCount {
        if Vx27iModeRuns(m) {
            want += 1
        }
    }
    if st.passed != want {
        sys.PrintErr("agent instances: passed={p}/{w} failing args mask={m} first failure arg={a} code={c}\n",
            (p: st.passed, w: want, m: st.fail_mask, a: st.fail_arg, c: st.fail_code)) else {}
    }
    Assert(st.passed == want)
}
