// Why: Verifies Array.prototype.push prototype fast-check invalidation and streamlined LiveShimCallNative/AdapterCallNative host dispatch.
// What: Tests Array.prototype.push across Ray/Glint/Helios with prototype element/accessor/setPrototypeOf mutations, and MakeSyncHostFnBindingRaw under GC stress and exception propagation.
// How: Drives live Inside evaluations and Cluster-registered + dynamic raw sync host bindings under StressGcEveryAlloc | StressVerifyHeap.

import oct_heap.halo
import oct_heap.word
import oct_jit.rt

const W6bPushProtoSrc: str = """
function runPushCases() {
    let sum = 0;
    const arr = [];
    for (let i = 0; i < 64; i++) {
        sum += arr.push(i);
    }
    if (arr.length !== 64 || arr[0] !== 0 || arr[63] !== 63) return -1;

    // Adding an indexed element to Array.prototype must remain observable.
    Array.prototype[0] = 777;
    const holey = [];
    holey.length = 1;
    holey.push(888);
    if (holey[0] !== 777 || holey[1] !== 888) return -2;
    delete Array.prototype[0];

    // Defining an indexed setter on Array.prototype must fire on push after warm-up.
    let apHits = 0;
    Object.defineProperty(Array.prototype, 2, {
        configurable: true,
        set(v) { apHits += v; },
    });
    const a2 = [10, 20];
    a2.push(33);
    delete Array.prototype[2];
    if (apHits !== 33) return -3;

    // Defining an indexed setter on Object.prototype must fire on push after warm-up.
    let opHits = 0;
    Object.defineProperty(Object.prototype, 1, {
        configurable: true,
        set(v) { opHits += v; },
    });
    const a3 = [10];
    a3.push(44);
    delete Object.prototype[1];
    if (opHits !== 44) return -4;

    // Changing Array.prototype's prototype must remain observable.
    const savedProto = Object.getPrototypeOf(Array.prototype);
    let customHits = 0;
    const customProto = {};
    Object.defineProperty(customProto, 0, {
        configurable: true,
        set(v) { customHits += v; },
    });
    Object.setPrototypeOf(Array.prototype, customProto);
    const a4 = [];
    a4.push(55);
    Object.setPrototypeOf(Array.prototype, savedProto);
    if (customHits !== 55) return -5;

    return sum;
}
runPushCases();
"""

W6bPushRunMode(w: mut Inside, p: mut &Probe, mode: rt.TierMode, name: str) {
    if mode != rt.TierMode.RayOnly && !rt.IsJsJitSupported() {
        return
    }
    p.That(TierSetMode(&w.env, mode))
    v := w.Eval(name, W6bPushProtoSrc) else {
        p.That(false)
        return
    }
    // 1 + 2 + ... + 64 = 2080
    p.That(word.IsInt32(v) && word.UnboxInt32(v) == 2080)
}

W6bPushBody(w: mut Inside, p: mut &Probe) {
    W6bPushRunMode(w, p, rt.TierMode.RayOnly, "w6b_push_ray.js")
    W6bPushRunMode(w, p, rt.TierMode.GlintFirst, "w6b_push_glint.js")
    W6bPushRunMode(w, p, rt.TierMode.HeliosO2Forced, "w6b_push_helios.js")
    hv := w.VerifyHeap() else { 1 }
    p.That(hv == 0)
}

test "Array.prototype.push fast check respects prototype elements, setters, and setPrototypeOf across tiers" (sys: &System) {
    Assert(RunInside(sys, W6bPushBody))
}

HostW6bClusterSum(env: mut NativeEnv, fp: u64): word.Value {
    a := CapiFrameArg(&*env, fp, 0)
    b := CapiFrameArg(&*env, fp, 1)
    if !word.IsInt32(a) || !word.IsInt32(b) {
        return CapiThrowTypeError(env, "w6b: expected int32")
    }
    sum := word.UnboxInt32(a) + word.UnboxInt32(b)
    return NativeBoxUtf8BytesInEnv(env, if (sum & 1) == 0 { "even".AsBytes() } else { "odd".AsBytes() })
}

HostW6bDynEcho(env: mut NativeEnv, fp: u64): word.Value {
    x := CapiFrameArg(&*env, fp, 0)
    if word.IsNull(x) {
        return CapiThrowTypeError(env, "w6b: null disallowed")
    }
    if word.IsInt32(x) {
        return word.BoxInt32(word.UnboxInt32(x) * 3 + 1)
    }
    return x
}

struct W6bHostState {
    a: &Arena
    ok: bool
    hv_ok: bool
}

W6bHostInsideBody(w: mut Inside, st: mut W6bHostState) {
    dyn_desc := MakeSyncHostFnDesc("__w6b_dyn", 1, true, true, false, false)
    w.DefineHostFunction("__w6b_dyn", MakeSyncHostFnBindingRaw(dyn_desc, HostW6bDynEcho)) else { return }

    src := """
    function driveHosts() {
        let dynSum = 0;
        let evenCount = 0;
        let caughtCluster = 0;
        let caughtDyn = 0;
        const rows = [];
        for (let i = 0; i < 400; i++) {
            const tag = __w6b_cluster(i, i + 1);
            if (tag === "odd") evenCount++;
            rows.push(tag);
            dynSum += __w6b_dyn(i);
            if ((i & 31) === 0) {
                try { __w6b_cluster("bad", 1); } catch (e) { if (e instanceof TypeError) caughtCluster++; }
                try { __w6b_dyn(null); } catch (e) { if (e instanceof TypeError) caughtDyn++; }
            }
        }
        return rows.length === 400 && evenCount === 400 && dynSum === 239800 && caughtCluster === 13 && caughtDyn === 13;
    }
    driveHosts();
    """

    for mode in [rt.TierMode.GlintFirst, rt.TierMode.HeliosO2Forced] {
        if rt.IsJsJitSupported() {
            if !TierSetMode(&w.env, mode) { return }
        }
        res := w.Eval("w6b_host.js", src) else { return }
        if res != word.True { return }
    }
    hv := w.VerifyHeap() else { return }
    st.hv_ok = hv == 0
    st.ok = true
}

W6bHostRunBody(e: mut Engine, sc: &Scope, st: mut W6bHostState) {
    _ = sc
    var c := e.NewCluster(st.a, ClusterOptions.Default()) else { return }
    cl_desc := MakeSyncHostFnDesc("__w6b_cluster", 2, true, true, false, false)
    if !c.RegisterHostFunction(MakeSyncHostFnBindingRaw(cl_desc, HostW6bClusterSum)) {
        c.Close(e)
        return
    }
    _ = c.Enter(&*e, st.a, none, st, W6bHostInsideBody) else {
        c.Close(e)
        return
    }
    c.Close(e)
}

test "MakeSyncHostFnBindingRaw via AdapterCallNative under StressGcEveryAlloc and exception propagation" (sys: &System) {
    var opts := Options.Default()
    opts.checks.stress = halo.StressGcEveryAlloc | halo.StressVerifyHeap
    var st := W6bHostState(a: sys.arena, ok: false, hv_ok: false)
    RunWithHeap[mut W6bHostState](sys.arena, sys.heap, sys.io, opts, mut st, W6bHostRunBody) else {
        Assert(false)
        return
    }
    Assert(st.ok && st.hv_ok)
}
