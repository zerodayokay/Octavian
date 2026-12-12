// I4: `String(int32)` from compile-time digit tables (oct_base.num decimal.mk), the agent's small-integer
// string cache (0..1023, exec/runtime conversions.mk) and Helios O2's dedicated `String(int32)` leaf
// (jit/helios/low_builtin.mk `LowEmitStringCall`, jit/rt/shim_builtin.mk `HeliosLeafInt32String`). One script runs in
// Ray, in Glint, under the default ladder and in forced Helios O2; every answer is checked against digits the script
// builds with integer arithmetic and `String.fromCharCode` (never against the engine's own number formatting):
// - the table edge 0, 1023 and 1024, the powers of ten, negatives, the int32 limits, 2^31 and -2^31 - 1 (doubles),
//   `-0`, int-valued doubles and 20,000 pseudo-random int32s;
// - one call site fed Int32s, then other values (a string, a double, `-0`, an object with `toString`, `undefined`,
//   `null`, a boolean, a Symbol), so the site's other branch runs too;
// - the cached small-integer Strings as property keys: `a[String(5)]` makes element 5, `Object.keys` lists index keys
//   first and in order, and `String(3) in arr`;
// - the global `String` replaced (by a function, then by a non-callable) after the site tiered up, and restored;
// - Strings kept across collections (a loop that allocates), checked after the collections.
// Under the default ladder the dedicated leaf must have run (`Inside.Int32StringCalls`), and the heap verifies after
// every mode. A second test checks the cache directly: the String of a small integer is one word, whatever path made it.

import oct_heap.word
import oct_jit.rt

const I4Script: str = """
(function () {
    let bad = 0;
    const fail = (tag) => { bad++; if (globalThis.__i4_first === undefined) globalThis.__i4_first = tag; };
    // Decimal digits of the integer n (|n| < 2^53) from arithmetic and char codes alone (`fromCharCode` read before
    // the global `String` is replaced below).
    const fromCharCode = String.fromCharCode;
    const digits = (n) => {
        if (n === 0) return "0";
        const neg = n < 0;
        let m = neg ? -n : n;
        let s = "";
        while (m > 0) { const d = m % 10; s = fromCharCode(48 + d) + s; m = (m - d) / 10; }
        return neg ? "-" + s : s;
    };
    const f64 = new Float64Array(1);
    const asDouble = (n) => { f64[0] = n; return f64[0]; };

    function edges() {
        if (String(0) !== "0") fail("e-0");
        if (String(1023) !== "1023") fail("e-1023");
        if (String(1024) !== "1024") fail("e-1024");
        if (String(-1) !== "-1") fail("e-m1");
        if (String(-1023) !== "-1023") fail("e-m1023");
        if (String(-1024) !== "-1024") fail("e-m1024");
        if (String(2147483647) !== "2147483647") fail("e-max");
        if (String(-2147483648) !== "-2147483648") fail("e-min");
        if (String(2147483648) !== "2147483648") fail("e-2p31");
        if (String(-2147483649) !== "-2147483649") fail("e-m2p31");
        if (String(-0) !== "0") fail("e-negzero");
        if (String(asDouble(5)) !== "5") fail("e-dbl5");
        if (String(asDouble(1023)) !== "1023") fail("e-dbl1023");
        if (String(asDouble(-0)) !== "0") fail("e-dblnegzero");
        if (String(asDouble(123456789)) !== "123456789") fail("e-dblbig");
    }
    function intCase(n) {
        let p = 1;
        for (let k = 0; k < n; k++) {
            const i = k & 1023;
            if (String(i) !== digits(i)) fail("i-small");
            if (String(-i) !== digits(-i)) fail("i-negsmall");
            const big = 1024 + k;
            if (String(big) !== digits(big)) fail("i-1024up");
            p = (p * 1103515245 + 12345) | 0;
            if (String(p) !== digits(p)) fail("i-rand");
            const t = (k % 10) | 0;
            const pow = [1, 10, 100, 1000, 10000, 100000, 1000000, 10000000, 100000000, 1000000000][t];
            if (String(pow) !== digits(pow)) fail("i-pow");
            if (String(pow - 1) !== digits(pow - 1)) fail("i-pow-1");
            if (String(-pow) !== digits(-pow)) fail("i-negpow");
        }
    }
    // One site, fed Int32s then everything else.
    function callString(v) { return String(v); }
    const sym = Symbol("z");
    const obj = { toString() { return "Q"; } };
    function mixed() {
        for (let k = 0; k < 2000; k++) { if (callString(k) !== digits(k)) fail("m-int"); }
        if (callString("s") !== "s") fail("m-str");
        if (callString(1.5) !== "1.5") fail("m-dbl");
        if (callString(-0) !== "0") fail("m-negzero");
        if (callString(obj) !== "Q") fail("m-obj");
        if (callString(undefined) !== "undefined") fail("m-undef");
        if (callString(null) !== "null") fail("m-null");
        if (callString(true) !== "true") fail("m-bool");
        if (callString(sym) !== "Symbol(z)") fail("m-sym");
        if (callString(2147483648) !== "2147483648") fail("m-2p31");
        if (callString(7) !== "7") fail("m-int-after");
    }
    // The cached Strings name elements.
    function keys() {
        const a = [];
        a[String(5)] = 1;
        if (a.length !== 6 || !(5 in a) || a[5] !== 1) fail("k-elem");
        const o = {};
        o.b = 1;
        o[String(1024)] = 2;
        o[String(7)] = 3;
        o[String(3)] = 4;
        if (Object.keys(o).join(",") !== "3,7,1024,b") fail("k-order");
        const arr = [0, 1, 2, 3];
        if (!(String(3) in arr) || String(4) in arr) fail("k-in");
        if (arr[String(2)] !== 2) fail("k-get");
    }
    // Strings that outlive collections.
    function keepAcross(n) {
        const kept = [];
        for (let k = 0; k < n; k++) {
            kept.push(String((k * 7919) | 0));
            if ((k & 255) === 0) { const junk = new Array(1024).fill(k); if (junk.length !== 1024) fail("g-junk"); }
        }
        for (let k = 0; k < n; k++) { if (kept[k] !== digits((k * 7919) | 0)) { fail("g-kept"); break; } }
    }
    for (let r = 0; r < 8; r++) { edges(); intCase(2500); mixed(); keys(); }
    keepAcross(20000);
    // The global String replaced after the site tiered up.
    const saved = globalThis.String;
    globalThis.String = function (v) { return "R" + v; };
    for (let k = 0; k < 50; k++) { if (callString(k) !== "R" + digits(k)) fail("r-fn"); }
    globalThis.String = 5;
    let threw = false;
    try { callString(1); } catch (e) { threw = e instanceof TypeError; }
    if (!threw) fail("r-noncallable");
    globalThis.String = saved;
    for (let r = 0; r < 4; r++) { mixed(); edges(); }
    return bad;
})()
"""

// Tier modes: the default ladder (Ray, Glint, then Helios O2, the production path) first, on an agent no other run
// touched; Helios O2 forced straight from Ray; Ray only; Glint only.
const I4ModeRay: int = 0
const I4ModeGlint: int = 1
const I4ModeDefault: int = 2
const I4ModeHelios: int = 3
const I4ModeCount: int = 4

// What the run answers when the script did not produce an int32.
const I4NotInt: i32 = -1

I4ModeOf(idx: int): rt.TierMode {
    if idx == I4ModeRay {
        return rt.TierMode.RayOnly
    }
    if idx == I4ModeGlint {
        return rt.TierMode.GlintFirst
    }
    if idx == I4ModeDefault {
        return rt.TierMode.Default
    }
    return rt.TierMode.HeliosO2Forced
}

I4Run(w: mut Inside): i32 {
    v := w.Eval("i4.js", I4Script) else { return I4NotInt }
    if !word.IsInt32(v) {
        return I4NotInt
    }
    return word.UnboxInt32(v)
}

I4Body(w: mut Inside, p: mut &Probe) {
    order: [I4ModeCount]int = [I4ModeDefault, I4ModeHelios, I4ModeRay, I4ModeGlint]
    for idx in order {
        if idx != I4ModeRay && !rt.IsJsJitSupported() {
            continue
        }
        p.That(TierSetMode(&w.env, I4ModeOf(idx)))
        before := w.Int32StringCalls()
        gcs := w.CollectionCount()
        p.That(I4Run(w) == 0)
        p.That(w.CollectionCount() > gcs)
        if idx == I4ModeDefault {
            // Helios O2 lowered the hot `String(int32)` sites to the dedicated leaf.
            p.That(w.Int32StringCalls() > before)
        }
        if idx == I4ModeRay || idx == I4ModeGlint {
            // Only Helios O2 calls the leaf.
            p.That(w.Int32StringCalls() == before)
        }
        hv := w.VerifyHeap() else { 1 }
        p.That(hv == 0)
    }
}

test "I4 String(int32): table edge, negatives, int32 limits, doubles, keys, replaced String and collections in every tier" (sys: &System) {
    Assert(RunInside(sys, I4Body))
}

// The String word `src` evaluates to, or `word.Undefined`.
I4StringWord(w: mut Inside, src: str): word.Value {
    v := w.Eval("i4w.js", src) else { return word.Undefined }
    return if word.IsString(v) { v } else { word.Undefined }
}

I4CacheBody(w: mut Inside, p: mut &Probe) {
    // Every path to the String of a small integer gives the agent's one cached word: an Int32, an int-valued double
    // (`Math.sqrt(25)`) and `-0`.
    five := I4StringWord(w, "String(5)")
    p.That(word.IsString(five))
    p.That(I4StringWord(w, "String(5)") == five)
    p.That(I4StringWord(w, "String(Math.sqrt(25))") == five)
    zero := I4StringWord(w, "String(0)")
    p.That(word.IsString(zero))
    p.That(I4StringWord(w, "String(-0)") == zero)
    top := I4StringWord(w, "String(1023)")
    p.That(word.IsString(top))
    p.That(I4StringWord(w, "String(1023)") == top)
    // Past the table: a fresh string per call.
    past := I4StringWord(w, "String(1024)")
    p.That(word.IsString(past))
    p.That(I4StringWord(w, "String(1024)") != past)
    hv := w.VerifyHeap() else { 1 }
    p.That(hv == 0)
}

test "I4 the String of an integer in 0..1023 is the agent's one cached atom, whatever path made it" (sys: &System) {
    Assert(RunInside(sys, I4CacheBody))
}
