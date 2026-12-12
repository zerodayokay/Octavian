// regression: live ES module bindings (`Op.LdModuleVar` / `Op.StModuleVar`) stay exact across Ray, Glint and
// Helios O2 while resolved through the native `JobQueue` module-record / internal-registry pin caches and the JIT
// generic-op fast path, including TDZ `ReferenceError`, live `let` mutation and stale (recycled) pin-handle rejection,
// and the one-entry cache ahead of the module-record map.

import oct_exec.runtime
import oct_heap.word
import oct_jit.rt

const Vx17ModuleSrc: str = """
const K = 7;
let counter = 0;
function f(x) { return x + K; }
export function bump() { counter += 1; return counter; }
class Box { constructor(v) { this.v = v; } }
function readLate() { return late; }
let tdzOk = false;
try { readLate(); } catch (e) { tdzOk = e instanceof ReferenceError; }
let late = 5;
function hot() { let s = 0; for (let i = 0; i < 1000; i++) { s = f(s) - K + 1; } return s; }
let total = 0;
for (let k = 0; k < 400; k++) { total += hot(); bump(); }
function readCounter() { return counter; }
let liveOk = true;
for (let k = 0; k < 2000; k++) { const before = readCounter(); bump(); if (readCounter() !== before + 1) liveOk = false; }
globalThis.__vx17 = { total, counter, tdzOk, lateAfter: readLate(), liveOk, box: new Box(K).v };
"""

const Vx17VerifySrc: str = "(function() { const r = globalThis.__vx17; if (!r) return -1; if (r.total !== 400000) return -2; if (r.counter !== 2400) return -3; if (!r.tdzOk) return -4; if (r.lateAfter !== 5) return -5; if (!r.liveOk) return -6; if (r.box !== 7) return -7; return 1; })()"

/// A function index no compiled module ever receives, used to plant a stale cache entry.
const Vx17PlantedFnIndex: u32 = 0xFFFF_FFF0

Vx17RunMode(w: mut Inside, p: mut &Probe, mode: rt.TierMode, name: str) {
    if mode != rt.TierMode.RayOnly && !rt.IsJsJitSupported() {
        return
    }
    p.That(TierSetMode(&w.env, mode))
    _ = w.EvalModule(name, Vx17ModuleSrc, 0) else {
        p.That(false)
        return
    }
    v := w.Eval("vx17_verify.js", Vx17VerifySrc) else {
        p.That(false)
        return
    }
    p.That(word.IsInt32(v) && word.UnboxInt32(v) == 1)
    p.That(w.env.jobs.CachedModRecCount() > 0)
    p.That(!w.env.jobs.CachedInternalRegPin().IsNone())
}

Vx17Body(w: mut Inside, p: mut &Probe) {
    Vx17RunMode(w, p, rt.TierMode.RayOnly, "vx17_ray.mjs")
    Vx17RunMode(w, p, rt.TierMode.GlintFirst, "vx17_glint.mjs")
    Vx17RunMode(w, p, rt.TierMode.HeliosO2Forced, "vx17_helios.mjs")
    // A cached handle whose pin slot was recycled (generation advanced) must never resolve to the new occupant.
    pin := runtime.PinJobRoot(mut w.env, word.BoxInt32(1)) else {
        p.That(false)
        return
    }
    w.env.jobs.CacheModRecPin(Vx17PlantedFnIndex, pin)
    runtime.UnpinJobRoot(mut w.env, pin)
    _ = runtime.PinJobRoot(mut w.env, word.BoxInt32(2)) else {
        p.That(false)
        return
    }
    p.That(runtime.FindModuleRecForFn(mut w.env, Vx17PlantedFnIndex).IsNone())
    p.That(runtime.TryLoadModuleVarFast(mut w.env, Vx17PlantedFnIndex, 0).IsNone())
    Vx17LastEntry(w, p)
    hv := w.VerifyHeap() else { 1 }
    p.That(hv == 0)
}

/// Two more planted function indexes for the one-entry cache ahead of the map.
const Vx17PlantedFnA: u32 = 0xFFFF_FFE0
const Vx17PlantedFnB: u32 = 0xFFFF_FFE1

// Pins a fresh object made by `src`; none when it cannot.
Vx17PinObject(w: mut Inside, src: str): ?u32 {
    v := w.Eval("vx17_obj.js", src) else { return none }
    if !word.IsObject(v) {
        return none
    }
    return runtime.PinJobRoot(mut w.env, v)
}

// The one-entry cache in front of `mod_rec_pins`: lookups alternating between two functions each get
// their own record, and caching a function's record again replaces what the cache remembered for it.
Vx17LastEntry(w: mut Inside, p: mut &Probe) {
    pin_a := Vx17PinObject(w, "({ m: 'a' })") else {
        p.That(false)
        return
    }
    pin_b := Vx17PinObject(w, "({ m: 'b' })") else {
        p.That(false)
        return
    }
    pin_c := Vx17PinObject(w, "({ m: 'c' })") else {
        p.That(false)
        return
    }
    obj_a := runtime.GetPinnedJobRoot(&w.env, pin_a)
    obj_b := runtime.GetPinnedJobRoot(&w.env, pin_b)
    obj_c := runtime.GetPinnedJobRoot(&w.env, pin_c)
    w.env.jobs.CacheModRecPin(Vx17PlantedFnA, pin_a)
    w.env.jobs.CacheModRecPin(Vx17PlantedFnB, pin_b)
    for k in 0..4 {
        _ = k
        got_a := runtime.FindModuleRecForFn(mut w.env, Vx17PlantedFnA) else { 0 }
        got_b := runtime.FindModuleRecForFn(mut w.env, Vx17PlantedFnB) else { 0 }
        p.That(got_a == obj_a && got_b == obj_b)
    }
    _ = runtime.FindModuleRecForFn(mut w.env, Vx17PlantedFnA)
    w.env.jobs.CacheModRecPin(Vx17PlantedFnA, pin_c)
    got := runtime.FindModuleRecForFn(mut w.env, Vx17PlantedFnA) else { 0 }
    p.That(got == obj_c)
    for pin in [pin_a, pin_b, pin_c] {
        runtime.UnpinJobRoot(mut w.env, pin)
    }
}

test "cached module records keep live ES bindings exact across Ray, Glint and Helios O2" (sys: &System) {
    Assert(RunInside(sys, Vx17Body))
}
