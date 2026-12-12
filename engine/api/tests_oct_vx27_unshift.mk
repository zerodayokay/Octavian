// Review B-1: `Array.prototype.unshift` onto an array with no room at the front reallocates into a
// fresh store whose window starts after a front gap (E11); the old elements must land after that gap, in the bulk
// same-kind nursery copy (`CopySameKindNursery`) as in the per-slot one. One script unshifts onto fresh arrays of every
// lattice kind, packed and holey (`[1, 2, 3].unshift(0)` must give `[0, 1, 2, 3]`), checks every element, hole and
// return value against values written into the script on every iteration of a hot loop, and runs in Ray, in Glint, in
// the default ladder and in forced Helios O2; the heap verifies (HV1) after every mode.

import oct_heap.word
import oct_jit.rt

const Vx27UnshiftScript: str = """
(function () {
    let bad = 0;
    const fail = (tag) => { bad++; if (globalThis.__vx27u_first === undefined) globalThis.__vx27u_first = tag; };
    const o0 = { k: 0 }, o1 = { k: 1 }, o2 = { k: 2 }, o3 = { k: 3 };
    // `a` must equal `want` element by element, a hole (an elision in `want`) only where `want` has one.
    const same = (tag, a, want) => {
        if (a.length !== want.length) { fail(tag + "-len"); return; }
        for (let i = 0; i < want.length; i++) {
            if ((i in a) !== (i in want)) { fail(tag + "-hole" + i); return; }
            if (!Object.is(a[i], want[i])) { fail(tag + "-at" + i); return; }
        }
    };
    const run = () => {
        let a;
        a = [1, 2, 3]; if (a.unshift(0) !== 4) fail("i-ret"); same("i", a, [0, 1, 2, 3]);
        a = [1.5, 2.5, 3.5]; if (a.unshift(0.5) !== 4) fail("d-ret"); same("d", a, [0.5, 1.5, 2.5, 3.5]);
        a = [o1, o2, o3]; if (a.unshift(o0) !== 4) fail("o-ret"); same("o", a, [o0, o1, o2, o3]);
        a = [1, "s", o1]; if (a.unshift(true) !== 4) fail("a-ret"); same("a", a, [true, 1, "s", o1]);
        a = [1, , 3]; if (a.unshift(0) !== 4) fail("hi-ret"); same("hi", a, [0, 1, , 3]);
        a = [1.5, , 3.5]; if (a.unshift(0.5) !== 4) fail("hd-ret"); same("hd", a, [0.5, 1.5, , 3.5]);
        a = [o1, , o3]; if (a.unshift(o0) !== 4) fail("ho-ret"); same("ho", a, [o0, o1, , o3]);
        a = [1, , "s"]; if (a.unshift(true) !== 4) fail("ha-ret"); same("ha", a, [true, 1, , "s"]);
        // Two items at once, then one more into the front room the reallocation left (in place).
        a = [1, 2, 3, 4, 5];
        if (a.unshift(-1, 0) !== 7) fail("m-ret");
        same("m", a, [-1, 0, 1, 2, 3, 4, 5]);
        if (a.unshift(-2) !== 8) fail("m2-ret");
        same("m2", a, [-2, -1, 0, 1, 2, 3, 4, 5]);
    };
    for (let k = 0; k < 400; k++) run();
    return bad;
})()
"""

// Tier modes, as in the builtin intrinsics test: Ray only, Glint only, the default ladder and Helios O2 forced.
const Vx27UnshiftModeRay: int = 0
const Vx27UnshiftModeGlint: int = 1
const Vx27UnshiftModeDefault: int = 2
const Vx27UnshiftModeHelios: int = 3
const Vx27UnshiftModeCount: int = 4

// What the run answers when the script did not produce an int32.
const Vx27UnshiftNotInt: i32 = -1

Vx27UnshiftModeOf(idx: int): rt.TierMode {
    if idx == Vx27UnshiftModeRay {
        return rt.TierMode.RayOnly
    }
    if idx == Vx27UnshiftModeGlint {
        return rt.TierMode.GlintFirst
    }
    if idx == Vx27UnshiftModeDefault {
        return rt.TierMode.Default
    }
    return rt.TierMode.HeliosO2Forced
}

// Runs the script: its failure count, or `Vx27UnshiftNotInt`.
Vx27UnshiftRun(w: mut Inside): i32 {
    v := w.Eval("vx27u.js", Vx27UnshiftScript) else { return Vx27UnshiftNotInt }
    if !word.IsInt32(v) {
        return Vx27UnshiftNotInt
    }
    return word.UnboxInt32(v)
}

Vx27UnshiftBody(w: mut Inside, p: mut &Probe) {
    order: [Vx27UnshiftModeCount]int = [Vx27UnshiftModeDefault, Vx27UnshiftModeHelios, Vx27UnshiftModeRay, Vx27UnshiftModeGlint]
    for idx in order {
        if idx != Vx27UnshiftModeRay && !rt.IsJsJitSupported() {
            continue
        }
        p.That(TierSetMode(&w.env, Vx27UnshiftModeOf(idx)))
        p.That(Vx27UnshiftRun(w) == 0)
        hv := w.VerifyHeap() else { 1 }
        p.That(hv == 0)
    }
}

test "B-1 Array.prototype.unshift that reallocates keeps every element in Ray, Glint and forced Helios O2" (sys: &System) {
    Assert(RunInside(sys, Vx27UnshiftBody))
}
