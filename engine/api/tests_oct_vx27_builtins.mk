// builtin call intrinsics (jit/helios/low_builtin.mk, jit/rt/shim_builtin.mk): `Math.floor(x)` inline,
// `Array.prototype.push(v)` and `String(v)` through the direct builtin leaf. One script runs in Ray, in Glint and in
// forced Helios O2, and must give the same answers in each: every case is checked on every iteration of a hot loop
// against values written into the script (never against another tier's answer), so a wrong fast path fails in the
// tier that took it. The cases cover each fast path's boundaries and every way the code must fall back:
// - floor: Int32s, doubles either side of zero, `-0` and `-0.5` (a Double `-0` / Int32 `-1`), NaN, the infinities,
//   values past int32, a string, an object whose `valueOf` counts its calls, `undefined`; `Math.floor` replaced after
//   the function tiered up;
// - String: Int32s, doubles (`-0`, `1e21`, NaN), strings, `undefined`, a Symbol, an object with `toString`, and the
//   global `String` replaced after tier-up;
// - push: packed Int32 / Double / object arrays growing past several capacities, kind changes, holey arrays,
//   frozen, sealed and non-extensible arrays and a non-writable `length` (TypeError, nothing stored), an indexed
//   setter on `Array.prototype` and on `Object.prototype` (the setter runs, nothing is stored on the array), index-0
//   data properties on both prototypes added after tier-up (writable: an own element is still created; read-only: a
//   TypeError), an array whose prototype was replaced, a Proxy prototype (its set trap takes the store), an
//   array-like `this`, and `Array.prototype.push` replaced after tier-up;
// - collections: pushes of fresh objects and `String` of an object whose `toString` allocates, in loops that collect
//   (the test checks the collection count rose in every mode).
// Under the default ladder the direct leaf must have taken its fast path (`Inside.BuiltinDirectCalls`), so the test fails if
// the intrinsics silently stop applying; the heap verifies after every mode.

import oct_heap.word
import oct_jit.rt

const Vx27bScript: str = """
(function () {
    let bad = 0;
    const fail = (tag) => { bad++; if (globalThis.__vx27b_first === undefined) globalThis.__vx27b_first = tag; };
    const isNegZero = (v) => v === 0 && 1 / v === -Infinity;

    // ---- Math.floor ----
    let calls = 0;
    const counted = { valueOf() { calls++; return 7.9; } };
    function floorCase(n) {
        for (let k = 0; k < n; k++) {
            const i = k & 1023;
            if (Math.floor(i) !== i) fail("f-int");
            if (Math.floor(i + 0.5) !== i) fail("f-half");
            if (Math.floor(-i - 0.5) !== -i - 1) fail("f-neg");
            if (!isNegZero(Math.floor(-0))) fail("f-negzero");
            const z = Math.floor(0.25);
            if (z !== 0 || isNegZero(z)) fail("f-poszero");
            if (Math.floor(-0.5) !== -1) fail("f-neg-half");
            if (!Number.isNaN(Math.floor(NaN))) fail("f-nan");
            if (Math.floor(Infinity) !== Infinity || Math.floor(-Infinity) !== -Infinity) fail("f-inf");
            if (Math.floor(2147483648.5) !== 2147483648) fail("f-big");
            if (Math.floor(-2147483649.5) !== -2147483650) fail("f-bigneg");
            if (Math.floor("3.7") !== 3) fail("f-str");
            if (!Number.isNaN(Math.floor(undefined))) fail("f-undef");
            const before = calls;
            if (Math.floor(counted) !== 7 || calls !== before + 1) fail("f-valueof");
        }
    }
    for (let r = 0; r < 8; r++) floorCase(1000);
    const savedFloor = Math.floor;
    Math.floor = function (x) { return "replaced:" + x; };
    for (let i = 0; i < 50; i++) { if (Math.floor(1.5) !== "replaced:1.5") fail("f-replaced"); }
    Math.floor = savedFloor;
    floorCase(50);

    // ---- String ----
    const sym = Symbol("k");
    const strObj = { toString() { return "T"; } };
    function stringCase(n) {
        for (let k = 0; k < n; k++) {
            const i = k & 4095;
            if (String(i) !== "" + i) fail("s-int");
            if (String(-i) !== (i === 0 ? "0" : "-" + i)) fail("s-negint");
            if (String(-0) !== "0") fail("s-negzero");
            if (String(1.5) !== "1.5") fail("s-dbl");
            if (String(1e21) !== "1e+21") fail("s-exp");
            if (String(NaN) !== "NaN") fail("s-nan");
            if (String("abc") !== "abc") fail("s-str");
            if (String(undefined) !== "undefined") fail("s-undef");
            if (String(sym) !== "Symbol(k)") fail("s-sym");
            if (String(strObj) !== "T") fail("s-obj");
        }
    }
    for (let r = 0; r < 8; r++) stringCase(1000);
    const savedString = globalThis.String;
    globalThis.String = function (v) { return "R" + v; };
    for (let i = 0; i < 50; i++) { if (String(2) !== "R2") fail("s-replaced"); }
    globalThis.String = savedString;
    stringCase(50);

    // ---- Array.prototype.push ----
    function pushInts(n) {
        const a = [];
        for (let i = 0; i < n; i++) { if (a.push(i) !== i + 1) fail("p-ret"); }
        return a;
    }
    function pushMixed(n) {
        const a = [];
        for (let i = 0; i < n; i++) {
            const v = (i % 3 === 0) ? i : (i % 3 === 1) ? i + 0.5 : { i };
            if (a.push(v) !== i + 1) fail("p-mixed-ret");
        }
        return a;
    }
    function pushInto(a, v) { return a.push(v); }
    function checkInts(a, n) {
        if (a.length !== n) fail("p-len");
        for (let i = 0; i < n; i++) { if (a[i] !== i) { fail("p-val"); break; } }
    }
    for (let k = 0; k < 300; k++) {
        const n = 1 + (k % 97);
        checkInts(pushInts(n), n);
        const m = pushMixed(n);
        if (m.length !== n) fail("p-mixed-len");
        for (let i = 0; i < n; i++) {
            const v = m[i];
            const ok = (i % 3 === 0) ? v === i : (i % 3 === 1) ? v === i + 0.5 : (typeof v === "object" && v.i === i);
            if (!ok) { fail("p-mixed-val"); break; }
        }
        const holey = [1, , 3];
        if (pushInto(holey, 4) !== 4 || holey.length !== 4 || 1 in holey || holey[3] !== 4) fail("p-holey");
        const long = [];
        long.length = 5;
        if (pushInto(long, "x") !== 6 || long[5] !== "x" || 0 in long) fail("p-long");
    }
    checkInts(pushInts(5000), 5000);
    // Arrays the fast path must refuse: nothing stored, a TypeError.
    const refused = [Object.freeze([1, 2]), Object.seal([1, 2]), Object.preventExtensions([1, 2])];
    const ro = [1, 2];
    Object.defineProperty(ro, "length", { writable: false });
    refused.push(ro);
    for (let k = 0; k < 200; k++) {
        for (const a of refused) {
            let threw = false;
            try { pushInto(a, 9); } catch (e) { threw = e instanceof TypeError; }
            if (!threw || a.length !== 2 || a[2] !== undefined) fail("p-refused");
        }
    }
    // An indexed setter on a prototype runs instead of a store.
    let seen = 0;
    Object.defineProperty(Array.prototype, "3", { configurable: true, set(v) { seen += v; } });
    for (let k = 0; k < 100; k++) {
        const a = [0, 1, 2];
        if (pushInto(a, 5) !== 4 || a.hasOwnProperty(3) || seen !== 5 * (k + 1)) fail("p-proto-setter");
    }
    delete Array.prototype[3];
    seen = 0;
    Object.defineProperty(Object.prototype, "2", { configurable: true, set(v) { seen += v; } });
    for (let k = 0; k < 100; k++) {
        const a = [0, 1];
        if (pushInto(a, 7) !== 3 || a.hasOwnProperty(2) || seen !== 7 * (k + 1)) fail("p-objproto-setter");
    }
    delete Object.prototype[2];
    // A replaced prototype with a setter; an array-like receiver.
    const custom = Object.create(Array.prototype, { 1: { configurable: true, set(v) { seen = -v; } } });
    for (let k = 0; k < 100; k++) {
        const a = [0];
        Object.setPrototypeOf(a, custom);
        if (pushInto(a, 4) !== 2 || a.hasOwnProperty(1) || seen !== -4) fail("p-setproto");
        const like = { length: 1, 0: "a" };
        if (Array.prototype.push.call(like, "b") !== 2 || like.length !== 2 || like[1] !== "b") fail("p-arraylike");
    }
    // A Proxy on the prototype chain: OrdinarySet hands the store to its set trap, so nothing is stored on the array.
    let trapped = 0;
    const proxyProto = new Proxy(Array.prototype, { set(t, key, v, recv) { trapped += v; return true; } });
    for (let k = 0; k < 100; k++) {
        const a = [0];
        Object.setPrototypeOf(a, proxyProto);
        if (pushInto(a, 3) !== 2 || a.length !== 2 || a.hasOwnProperty(1) || trapped !== 3 * (k + 1)) fail("p-proxy-proto");
    }
    // Index-0 properties on either prototype, added after the push site tiered up and seen by the same compiled
    // code: a plain writable data property leaves the push creating its own element; a non-writable one makes the
    // push a TypeError that stores nothing.
    Array.prototype[0] = "ap0";
    for (let k = 0; k < 100; k++) {
        const a = [];
        if (pushInto(a, k) !== 1 || !a.hasOwnProperty(0) || a[0] !== k) fail("p-ap0-data");
    }
    delete Array.prototype[0];
    Object.defineProperty(Array.prototype, "0", { configurable: true, writable: false, value: "ro" });
    for (let k = 0; k < 100; k++) {
        const a = [];
        let threw = false;
        try { pushInto(a, k); } catch (e) { threw = e instanceof TypeError; }
        if (!threw || a.length !== 0 || a.hasOwnProperty(0)) fail("p-ap0-readonly");
    }
    delete Array.prototype[0];
    Object.prototype[0] = "op0";
    for (let k = 0; k < 100; k++) {
        const a = [];
        if (pushInto(a, k) !== 1 || !a.hasOwnProperty(0) || a[0] !== k) fail("p-op0-data");
    }
    delete Object.prototype[0];
    Object.defineProperty(Object.prototype, "0", { configurable: true, writable: false, value: "ro" });
    for (let k = 0; k < 100; k++) {
        const a = [];
        let threw = false;
        try { pushInto(a, k); } catch (e) { threw = e instanceof TypeError; }
        if (!threw || a.length !== 0 || a.hasOwnProperty(0)) fail("p-op0-readonly");
    }
    delete Object.prototype[0];
    // Collections while the leaf runs: pushed objects and `String` results survive moving collections, and a
    // `toString` that allocates runs inside the leaf's fallback.
    let made = 0;
    const allocating = { toString() { made++; return "y".repeat(256) + made; } };
    function pushGc(n) {
        const a = [];
        for (let i = 0; i < n; i++) {
            a.push({ i, s: "v" + i });
            if ((i & 63) === 0) { const junk = new Array(512).fill(i); if (junk.length !== 512) fail("p-gc-junk"); }
        }
        return a;
    }
    function stringGc(n) {
        let last = "";
        for (let i = 0; i < n; i++) { last = String(allocating); }
        return last;
    }
    for (let k = 0; k < 40; k++) {
        const a = pushGc(2000);
        if (a.length !== 2000) fail("p-gc-len");
        for (let i = 0; i < a.length; i += 97) { if (a[i].i !== i || a[i].s !== "v" + i) { fail("p-gc-val"); break; } }
        const before = made;
        const last = stringGc(200);
        if (made !== before + 200 || last.length !== 256 + String(made).length || last.slice(256) !== String(made)) fail("s-gc");
    }
    // After all that, the plain fast path still works and gives exact answers.
    for (let k = 0; k < 200; k++) checkInts(pushInts(1 + (k % 33)), 1 + (k % 33));
    const savedPush = Array.prototype.push;
    Array.prototype.push = function (v) { return "P" + v; };
    for (let k = 0; k < 50; k++) { if (pushInto([], 3) !== "P3") fail("p-replaced"); }
    Array.prototype.push = savedPush;
    for (let k = 0; k < 50; k++) checkInts(pushInts(10), 10);
    return bad;
})()
"""

// Tier modes: Ray only, Glint only, the default ladder (Ray, Glint, then Helios O2, the production path) and Helios O2
// forced straight from Ray (whose call samples name the builtin targets too, `TierHooks.sampled_natives`).
const Vx27bModeRay: int = 0
const Vx27bModeGlint: int = 1
const Vx27bModeDefault: int = 2
const Vx27bModeHelios: int = 3
const Vx27bModeCount: int = 4

// What the run answers when the script did not produce an int32.
const Vx27bNotInt: i32 = -1

Vx27bModeOf(idx: int): rt.TierMode {
    if idx == Vx27bModeRay {
        return rt.TierMode.RayOnly
    }
    if idx == Vx27bModeGlint {
        return rt.TierMode.GlintFirst
    }
    if idx == Vx27bModeDefault {
        return rt.TierMode.Default
    }
    return rt.TierMode.HeliosO2Forced
}

// Runs the script: its failure count, or `Vx27bNotInt`.
Vx27bRun(w: mut Inside): i32 {
    v := w.Eval("vx27b.js", Vx27bScript) else { return Vx27bNotInt }
    if !word.IsInt32(v) {
        return Vx27bNotInt
    }
    return word.UnboxInt32(v)
}

Vx27bBody(w: mut Inside, p: mut &Probe) {
    // The default ladder runs first, on an agent no earlier run touched, so its fast-path count does not depend on what
    // earlier runs leave behind (builtins replaced and restored, element stores the prototype setters gave
    // `Array.prototype` and `Object.prototype`, which every later push must refuse).
    order: [Vx27bModeCount]int = [Vx27bModeDefault, Vx27bModeHelios, Vx27bModeRay, Vx27bModeGlint]
    for idx in order {
        if idx != Vx27bModeRay && !rt.IsJsJitSupported() {
            continue
        }
        p.That(TierSetMode(&w.env, Vx27bModeOf(idx)))
        before := w.BuiltinDirectCalls()
        gcs := w.CollectionCount()
        p.That(Vx27bRun(w) == 0)
        // The script's allocation-heavy cases collected while its builtin calls ran.
        p.That(w.CollectionCount() > gcs)
        if idx == Vx27bModeDefault {
            // The direct leaf ran its fast path: the push and String sites tiered up to Helios O2 with Glint's call
            // feedback naming their builtin.
            p.That(w.BuiltinDirectCalls() > before)
        }
        hv := w.VerifyHeap() else { 1 }
        p.That(hv == 0)
    }
}

test "builtins: Math.floor, Array.prototype.push and String agree in Ray, Glint and forced Helios O2, with every fallback" (sys: &System) {
    Assert(RunInside(sys, Vx27bBody))
}
