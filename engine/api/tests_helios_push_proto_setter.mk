// Why: Helios's packed append (one-argument `push`, and a store at `arr[arr.length]`) skips [[Set]] only while
// %Array.prototype% and %Object.prototype% hold no elements. A call inside the loop can give one of them an indexed
// setter, and from then on that index must reach the setter: the emptiness checks must not run once for the loop.
// What: Hot loops that call `Object.defineProperty` on every iteration and, on the k-th, give a prototype a setter at
// the index the next append writes; by `push` and by a keyed append, on each prototype; in Ray, in Helios O2 code
// compiled before the setter existed, and in a top-level loop entered by OSR. Each result is compared with the spec's.
// How: Each case runs in a child process through `TierLiveRunChild`, so no earlier case has touched the prototypes.
// The call is reached on every warm-up iteration with a plain object as its target, so no branch of the loop is cold
// and the call stays in the compiled loop; each O2 case checks that compiled code ran. Whether that code holds the
// packed-append arm is not observable here (tests_low_push_guards.mk checks the lowered graph); these cases pin the
// results, which must match the spec in every tier.

import oct_heap.word
import oct_jit.rt

const HppRayMode: str = "hpp-ray"
const HppPushArrayMode: str = "hpp-o2-push-array"
const HppPushObjectMode: str = "hpp-o2-push-object"
const HppKeyedArrayMode: str = "hpp-o2-keyed-array"
const HppKeyedObjectMode: str = "hpp-o2-keyed-object"
const HppOsrMode: str = "hpp-o2-osr"

// `targets[hit]` picks the plain object, or on iteration k the prototype, with no branch: a branch first taken at k
// would leave the compiled code before the append this test is about.
const HppKernelSrc: str = """
var __hits = 0, __last = -1;
var __desc = { set: function (v) { __hits++; __last = v; }, configurable: true };
function hppPush(arr, n, k, targets) {
    for (var i = 0; i < n; i++) {
        var hit = (i === k) | 0;
        Object.defineProperty(targets[hit], hit * arr.length, __desc);
        arr.push(i);
    }
    return arr.length;
}
function hppKeyed(arr, n, k, targets) {
    for (var i = 0; i < n; i++) {
        var hit = (i === k) | 0;
        Object.defineProperty(targets[hit], hit * arr.length, __desc);
        arr[arr.length] = i;
    }
    return arr.length;
}
function hppRun(fill, n, k, proto) {
    __hits = 0; __last = -1;
    var arr = [];
    var len = fill(arr, n, k, [{}, proto]);
    var own = Object.prototype.hasOwnProperty.call(arr, k);
    var at = arr[k], next = arr[k + 1];
    delete proto[k];
    return __hits + ":" + __last + ":" + len + ":" + own + ":" + at + ":" + next;
}
function hppWarm(rounds) {
    var s = 0;
    for (var r = 0; r < rounds; r++) {
        s += hppPush([], 64, -1, [{}, {}]) + hppKeyed([], 64, -1, [{}, {}]);
    }
    return s;
}
"""

const HppWarm: str = "hppWarm(400);"

// `push` sets length past the index the setter took, so later pushes are plain. A keyed append never creates the
// index, so every later iteration reaches the setter again and the length stays at the index.
const HppPushWant: str = "1:100:200:false:undefined:101"
const HppKeyedWant: str = "100:199:100:false:undefined:undefined"

const HppOsrSrc: str = """
var __osr_arr = [], __osr_t = [{}, Array.prototype];
__hits = 0; __last = -1;
for (var __i = 0; __i < 40000; __i++) {
    var __hit = (__i === 30000) | 0;
    Object.defineProperty(__osr_t[__hit], __hit * __osr_arr.length, __desc);
    __osr_arr.push(__i);
}
__hits + ":" + __last + ":" + __osr_arr.length + ":" + Object.prototype.hasOwnProperty.call(__osr_arr, 30000) + ":" +
    __osr_arr[30000] + ":" + __osr_arr[30001];
"""
const HppOsrWant: str = "1:30000:40000:false:undefined:30001"

// The string `src` evaluates to equals `want`.
HppIs(w: mut Inside, name: str, src: str, want: str): bool {
    v := w.Eval(name, src) else { return false }
    if w.TakeException() != word.Undefined {
        return false
    }
    text := w.ReadJsString(w.a, v) else { return false }
    got := text else { return false }
    return got == want
}

HppRay(w: mut Inside, stage: mut int): bool {
    *stage = 1
    if !rt.LiveTierSetMode(&w.env, rt.TierMode.RayOnly) {
        return false
    }
    _ = w.Eval("hpp-defs.js", HppKernelSrc) else { return false }
    *stage = 2
    if !HppIs(w, "hpp-1.js", "hppRun(hppPush, 200, 100, Array.prototype);", HppPushWant) {
        return false
    }
    *stage = 3
    if !HppIs(w, "hpp-2.js", "hppRun(hppPush, 200, 100, Object.prototype);", HppPushWant) {
        return false
    }
    *stage = 4
    if !HppIs(w, "hpp-3.js", "hppRun(hppKeyed, 200, 100, Array.prototype);", HppKeyedWant) {
        return false
    }
    *stage = 5
    if !HppIs(w, "hpp-4.js", "hppRun(hppKeyed, 200, 100, Object.prototype);", HppKeyedWant) {
        return false
    }
    *stage = 6
    return HppIs(w, "hpp-osr.js", HppOsrSrc, HppOsrWant)
}

// Warms the kernels into Helios O2 with no setter anywhere, then runs `run` once in compiled code and expects `want`.
HppO2(w: mut Inside, stage: mut int, run: str, want: str): bool {
    *stage = 1
    if !rt.LiveTierSetMode(&w.env, rt.TierMode.HeliosO2Forced) {
        return false
    }
    st0 := TierStats(&w.env) else { return false }
    _ = w.Eval("hpp-defs.js", HppKernelSrc) else { return false }
    _ = w.Eval("hpp-warm.js", HppWarm) else { return false }
    st1 := TierStats(&w.env) else { return false }
    *stage = 2
    if st1.helios_fns <= st0.helios_fns || w.TakeException() != word.Undefined {
        return false
    }
    *stage = 3
    if !HppIs(w, "hpp-run.js", run, want) {
        return false
    }
    st2 := TierStats(&w.env) else { return false }
    *stage = 4
    return st2.helios_entries > st1.helios_entries
}

HppPushArray(w: mut Inside, stage: mut int): bool {
    return HppO2(w, stage, "hppRun(hppPush, 200, 100, Array.prototype);", HppPushWant)
}

HppPushObject(w: mut Inside, stage: mut int): bool {
    return HppO2(w, stage, "hppRun(hppPush, 200, 100, Object.prototype);", HppPushWant)
}

HppKeyedArray(w: mut Inside, stage: mut int): bool {
    return HppO2(w, stage, "hppRun(hppKeyed, 200, 100, Array.prototype);", HppKeyedWant)
}

HppKeyedObject(w: mut Inside, stage: mut int): bool {
    return HppO2(w, stage, "hppRun(hppKeyed, 200, 100, Object.prototype);", HppKeyedWant)
}

HppOsr(w: mut Inside, stage: mut int): bool {
    *stage = 1
    if !rt.LiveTierSetMode(&w.env, rt.TierMode.HeliosO2Forced) {
        return false
    }
    _ = w.Eval("hpp-defs.js", HppKernelSrc) else { return false }
    st0 := TierStats(&w.env) else { return false }
    *stage = 2
    if !HppIs(w, "hpp-osr.js", HppOsrSrc, HppOsrWant) {
        return false
    }
    st1 := TierStats(&w.env) else { return false }
    *stage = 3
    return st1.osr_entries > st0.osr_entries
}

test "a prototype setter installed during a loop is reached by push and keyed appends in Ray" (sys: &System) {
    Assert(TierLiveRunChild(sys, HppRayMode, HppRay))
}

test "Helios O2 push reaches an Array.prototype setter installed during the loop" (sys: &System) {
    Assert(TierLiveRunChild(sys, HppPushArrayMode, HppPushArray))
}

test "Helios O2 push reaches an Object.prototype setter installed during the loop" (sys: &System) {
    Assert(TierLiveRunChild(sys, HppPushObjectMode, HppPushObject))
}

test "Helios O2 keyed append reaches an Array.prototype setter installed during the loop" (sys: &System) {
    Assert(TierLiveRunChild(sys, HppKeyedArrayMode, HppKeyedArray))
}

test "Helios O2 keyed append reaches an Object.prototype setter installed during the loop" (sys: &System) {
    Assert(TierLiveRunChild(sys, HppKeyedObjectMode, HppKeyedObject))
}

test "a Helios O2 OSR loop's push reaches an Array.prototype setter installed during the loop" (sys: &System) {
    Assert(TierLiveRunChild(sys, HppOsrMode, HppOsr))
}
