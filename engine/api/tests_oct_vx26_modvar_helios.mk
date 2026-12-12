// regression: Helios reads a live module binding through `HeliosClusterLdModuleVar`, which takes the
// binding's slot recorded at tier-up instead of re-decoding the instruction. Adjacent reads must each get their own
// slot, a read of an uninitialized binding from compiled code must still throw the TDZ `ReferenceError` through the
// generic fallback, and `let` updates must stay live, in every tier.

import oct_heap.word
import oct_jit.rt

const Vx26ModuleSrc: str = """
const A = 1;
const B = 20;
const C = 300;
let m = 4000;
function sum4() { return A + B + C + m; }
function readLate() { return late; }
let tdzHits = 0;
for (let i = 0; i < 3000; i++) { try { readLate(); } catch (e) { if (e instanceof ReferenceError) tdzHits++; } }
let late = 9;
let sumOk = true;
for (let i = 0; i < 3000; i++) { if (sum4() !== 4321) sumOk = false; }
m = 50000;
let liveOk = true;
for (let i = 0; i < 3000; i++) { if (sum4() !== 50321) liveOk = false; }
let lateOk = true;
for (let i = 0; i < 3000; i++) { if (readLate() !== 9) lateOk = false; }
globalThis.__vx26 = { tdzHits, sumOk, liveOk, lateOk };
"""

const Vx26VerifySrc: str = "(function() { const r = globalThis.__vx26; if (!r) return -1; if (r.tdzHits !== 3000) return -2; if (!r.sumOk) return -3; if (!r.liveOk) return -4; if (!r.lateOk) return -5; return 1; })()"

Vx26RunMode(w: mut Inside, p: mut &Probe, mode: rt.TierMode, name: str) {
    if mode != rt.TierMode.RayOnly && !rt.IsJsJitSupported() {
        return
    }
    p.That(TierSetMode(&w.env, mode))
    _ = w.EvalModule(name, Vx26ModuleSrc, 0) else {
        p.That(false)
        return
    }
    v := w.Eval("vx26_verify.js", Vx26VerifySrc) else {
        p.That(false)
        return
    }
    p.That(word.IsInt32(v) && word.UnboxInt32(v) == 1)
}

Vx26Body(w: mut Inside, p: mut &Probe) {
    Vx26RunMode(w, p, rt.TierMode.RayOnly, "vx26_ray.mjs")
    Vx26RunMode(w, p, rt.TierMode.GlintFirst, "vx26_glint.mjs")
    Vx26RunMode(w, p, rt.TierMode.HeliosO2Forced, "vx26_helios.mjs")
    hv := w.VerifyHeap() else { 1 }
    p.That(hv == 0)
}

test "Helios module-binding reads keep adjacent slots, TDZ throws and live updates exact in every tier" (sys: &System) {
    Assert(RunInside(sys, Vx26Body))
}
