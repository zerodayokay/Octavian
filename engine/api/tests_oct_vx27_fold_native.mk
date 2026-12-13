// regression for two Helios fast paths:
// - A read of an initialized module-owned `const` holding a non-reference primitive compiles to the constant itself.
//   Every primitive kind must read back exact. A `const` holding an object must not fold, so property updates stay
//   visible. A `let` must stay live. A `const` read before its initialization must still throw the TDZ
//   `ReferenceError`, also from compiled code.
// - `AdapterCallNative` skips `Classify` when the callee is exactly the frame's native function. One call site fed
//   natives, bound natives, closures and class constructors must still dispatch each correctly, and calling a class
//   constructor without `new` must still throw a `TypeError`.

import oct_heap.word
import oct_jit.rt

const Vx27fModuleSrc: str = """
const I = 7;
const D = 2.5;
const T = true;
const N = null;
const U = undefined;
const O = { n: 1 };
let L = 10;
function readEarly() { return EARLY; }
let tdzHits = 0;
for (let i = 0; i < 3000; i++) { try { readEarly(); } catch (e) { if (e instanceof ReferenceError) tdzHits++; } }
const EARLY = 5;
function prims() { return I + D + (T ? 100 : 0) + (N === null ? 1000 : 0) + (U === undefined ? 10000 : 0) + L + O.n; }
let primOk = true;
for (let i = 0; i < 3000; i++) { if (prims() !== 11120.5) primOk = false; }
O.n = 2;
L = 20;
let liveOk = true;
for (let i = 0; i < 3000; i++) { if (prims() !== 11131.5) liveOk = false; }
let earlyOk = true;
for (let i = 0; i < 3000; i++) { if (readEarly() !== 5) earlyOk = false; }
function call1(f, x) { return f(x); }
class K { constructor() { this.k = 1; } }
const boundAbs = Math.abs.bind(null);
const neg = (x) => -x;
let callOk = true;
let classThrows = 0;
for (let i = 0; i < 4000; i++) {
    const m = i % 4;
    if (m === 0 && call1(Math.abs, -i) !== i) callOk = false;
    if (m === 1 && call1(boundAbs, -i) !== i) callOk = false;
    if (m === 2 && call1(neg, i) !== -i) callOk = false;
    if (m === 3) { try { call1(K, i); callOk = false; } catch (e) { if (e instanceof TypeError) classThrows++; } }
}
globalThis.__vx27f = { tdzHits, primOk, liveOk, earlyOk, callOk, classThrows };
"""

const Vx27fVerifySrc: str = "(function() { const r = globalThis.__vx27f; if (!r) return -1; if (r.tdzHits !== 3000) return -2; if (!r.primOk) return -3; if (!r.liveOk) return -4; if (!r.earlyOk) return -5; if (!r.callOk) return -6; if (r.classThrows !== 1000) return -7; return 1; })()"

Vx27fRunMode(w: mut Inside, p: mut &Probe, mode: rt.TierMode, name: str) {
    if mode != rt.TierMode.RayOnly && !rt.IsJsJitSupported() {
        return
    }
    p.That(TierSetMode(&w.env, mode))
    _ = w.EvalModule(name, Vx27fModuleSrc, 0) else {
        p.That(false)
        return
    }
    v := w.Eval("vx27f_verify.js", Vx27fVerifySrc) else {
        p.That(false)
        return
    }
    p.That(word.IsInt32(v) && word.UnboxInt32(v) == 1)
}

Vx27fBody(w: mut Inside, p: mut &Probe) {
    Vx27fRunMode(w, p, rt.TierMode.RayOnly, "vx27f_ray.mjs")
    Vx27fRunMode(w, p, rt.TierMode.GlintFirst, "vx27f_glint.mjs")
    Vx27fRunMode(w, p, rt.TierMode.HeliosO2Forced, "vx27f_helios.mjs")
    hv := w.VerifyHeap() else { 1 }
    p.That(hv == 0)
}

test "folded module const primitives, live let/object bindings, TDZ throws and exact native calls in every tier" (sys: &System) {
    Assert(RunInside(sys, Vx27fBody))
}
