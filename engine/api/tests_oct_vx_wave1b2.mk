// Comprehensive Wave 1B.2 E2E & regression tests in `engine/api`:
//   - D6: O(1) `Inside.ObjectHasElements` & `ObjectShapeLayout` (`is_default_object_proto`, `is_null_proto`).
//   - D2: Live Helios O2 `BrandSlot` 3-instruction inline accessors (`0` slow host calls after O2 entry) + deopt soundness.
//   - D3: Live Helios O2 `fast_ok` host calls (zero `VmStack` push), `has_this` method dispatch, coercion deopt, & throw propagation.
//   - D4: Live Helios O2 `CreateClosure` promotion (`ParentReg`/`ParentCell`/`ParentCapture` & nested closures) under GC stress.
//   - D5: Live Helios O2 unshared `ArrayBuffer` TypedArray (`Uint8Array` + sub-view, `Int32Array`, `Float64Array`) + detach deopt.

import oct_exec.runtime
import oct_heap.halo
import oct_heap.word
import std.atomic

const W1b2NoSlots: []BrandSlotDesc = []

const W1b2BaseSlots: []BrandSlotDesc = [
    BrandSlotDesc(
        name: "count",
        slot_index: 0,
        member_offset: NativeMemberSlotOffset(0),
        has_getter: true,
        has_setter: true,
        is_ref_slot: false,
        is_weak_slot: false,
    ),
    BrandSlotDesc(
        name: "tag",
        slot_index: 1,
        member_offset: NativeMemberSlotOffset(1),
        has_getter: true,
        has_setter: true,
        is_ref_slot: false,
        is_weak_slot: false,
    ),
]

const W1b2HostArgNum: u64 = u64(runtime.HostFastArgNumber)
const W1b2HostArgStr: u64 = u64(runtime.HostFastArgString)

W1b2NewProbe(): O13Probe {
    return O13Probe(
        seen: atomic.Atomic[u32].New(0),
        failed: atomic.Atomic[u32].New(0),
        first_fail: atomic.Atomic[u32].New(0),
        census_blocks: atomic.Atomic[u64].New(0),
    )
}

W1b2EvalOk(w: mut Inside, name: str, src: str): ?word.Value {
    v := w.Eval(name, src) else { return none }
    if w.TakeException() != word.Undefined {
        return none
    }
    return some(v)
}

W1b2RunSimple(sys: &System, stress: u32, body: InsideBody[&O13Probe]): bool {
    return RunO13Embed(sys, stress, false, false, body)
}

// ===========================================================================
// Deliverable 6: `Inside.ObjectHasElements` & `ObjectShapeLayout` proto flags
// ===========================================================================

BodyWave1b2D6ProtoAndElements(w: mut Inside, p_ref: mut &O13Probe) {
    p := *p_ref
    v_elem := W1b2EvalOk(w, "d6_elem.js", "({ 0: 'a' })") else {
        p.Check(false)
        return
    }
    v_arr := W1b2EvalOk(w, "d6_arr.js", "[10, 20, 30]") else {
        p.Check(false)
        return
    }
    v_named := W1b2EvalOk(w, "d6_named.js", "({ a: 1, b: 2 })") else {
        p.Check(false)
        return
    }
    v_empty := W1b2EvalOk(w, "d6_empty.js", "({})") else {
        p.Check(false)
        return
    }
    v_null_proto := W1b2EvalOk(w, "d6_nullp.js", "Object.assign(Object.create(null), { k: 7 })") else {
        p.Check(false)
        return
    }
    v_custom_proto := W1b2EvalOk(w, "d6_custp.js", "Object.assign(Object.create({ x: 1 }), { y: 2 })") else {
        p.Check(false)
        return
    }

    // O(1) header check for indexed elements.
    p.Check(w.ObjectHasElements(v_elem))
    p.Check(w.ObjectHasElements(v_arr))
    p.Check(!w.ObjectHasElements(v_named))
    p.Check(!w.ObjectHasElements(v_empty))
    p.Check(!w.ObjectHasElements(word.BoxInt32(42)))
    p.Check(!w.ObjectHasElements(word.Undefined))
    p.Check(!w.ObjectHasElements(word.Null))
    p.Check(!w.ObjectHasElements(word.True))

    // Prototype flags on `ObjectShapeLayout`.
    var out_fields := List[ShapedFieldDesc].New(w.a)
    sid_empty := w.ObjectShapeId(v_empty) else {
        p.Check(false)
        return
    }
    if lay_empty := w.InspectObjectShapeLayout(sid_empty, mut out_fields) else { none } {
        p.Check(lay_empty.is_default_object_proto && !lay_empty.is_null_proto)
    } else {
        p.Check(false)
    }
    sid_named := w.ObjectShapeId(v_named) else {
        p.Check(false)
        return
    }
    if lay_named := w.InspectObjectShapeLayout(sid_named, mut out_fields) else { none } {
        p.Check(lay_named.is_default_object_proto && !lay_named.is_null_proto && lay_named.prop_count == 2)
    } else {
        p.Check(false)
    }
    sid_null := w.ObjectShapeId(v_null_proto) else {
        p.Check(false)
        return
    }
    if lay_null := w.InspectObjectShapeLayout(sid_null, mut out_fields) else { none } {
        p.Check(lay_null.is_null_proto && !lay_null.is_default_object_proto && lay_null.prop_count == 1)
    } else {
        p.Check(false)
    }
    sid_custom := w.ObjectShapeId(v_custom_proto) else {
        p.Check(false)
        return
    }
    if lay_custom := w.InspectObjectShapeLayout(sid_custom, mut out_fields) else { none } {
        p.Check(!lay_custom.is_default_object_proto && !lay_custom.is_null_proto && lay_custom.prop_count == 1)
    } else {
        p.Check(false)
    }

    // B-3 regression: Proxy, ArrayBuffer, TypedArray, String wrapper, and Proxy-over-Array!
    v_proxy_obj := W1b2EvalOk(w, "d6_proxy_obj.js", "new Proxy({ a: 1 }, {})") else {
        p.Check(false)
        return
    }
    v_ab := W1b2EvalOk(w, "d6_ab.js", "new ArrayBuffer(16)") else {
        p.Check(false)
        return
    }
    v_u8 := W1b2EvalOk(w, "d6_u8.js", "new Uint8Array([1, 2])") else {
        p.Check(false)
        return
    }
    v_str_wrap := W1b2EvalOk(w, "d6_str_wrap.js", "new String('ab')") else {
        p.Check(false)
        return
    }
    v_proxy_arr := W1b2EvalOk(w, "d6_proxy_arr.js", "new Proxy([1, 2], {})") else {
        p.Check(false)
        return
    }
    sid_proxy := w.ObjectShapeId(v_proxy_obj) else {
        p.Check(false)
        return
    }
    if lay_proxy := w.InspectObjectShapeLayout(sid_proxy, mut out_fields) else { none } {
        p.Check(!lay_proxy.is_default_object_proto && !lay_proxy.is_null_proto)
    } else {
        p.Check(false)
    }
    p.Check(!w.ObjectHasElements(v_ab))
    p.Check(w.ObjectHasElements(v_u8))
    p.Check(w.ObjectHasElements(v_str_wrap))
    p.Check(w.ObjectHasElements(v_proxy_obj))
    p.Check(w.ObjectHasElements(v_proxy_arr))

    hv := w.VerifyHeap() else { 1 }
    p.Check(hv == 0)
}

test "Wave 1B.2 D6: Inside.ObjectHasElements and ObjectShapeLayout prototype flags" (sys: &System) {
    Assert(W1b2RunSimple(sys, halo.StressVerifyHeap, BodyWave1b2D6ProtoAndElements))
}

// ===========================================================================
// Deliverable 2: Live Helios O2 `BrandSlot` 3-instruction inline accessors
// ===========================================================================

BodyWave1b2D2BrandSlot(w: mut Inside, p_ref: mut &O13Probe) {
    p := *p_ref
    batch: [3]NativeClassDesc = [
        NativeClassDesc(
            name: "W1b2Base",
            parent_name: "",
            member_count: 2,
            weak_slot_mask: 0,
            has_external: false,
            brand_slots: W1b2BaseSlots,
            methods: EmptyNativeClassMethods,
            ctor: none,
            trace: none,
        ),
        NativeClassDesc(
            name: "W1b2Sub",
            parent_name: "W1b2Base",
            member_count: 2,
            weak_slot_mask: 0,
            has_external: false,
            brand_slots: W1b2NoSlots,
            methods: EmptyNativeClassMethods,
            ctor: none,
            trace: none,
        ),
        NativeClassDesc(
            name: "W1b2Other",
            parent_name: "",
            member_count: 2,
            weak_slot_mask: 0,
            has_external: false,
            brand_slots: W1b2NoSlots,
            methods: EmptyNativeClassMethods,
            ctor: none,
            trace: none,
        ),
    ]
    ids := w.RegisterNativeClasses(w.a, &batch) else {
        p.Check(false)
        return
    }
    p.Check(ids.Len() == 3)
    w.SealNativeClassHierarchy()
    b_inst := w.AllocOldNativeInstance(ids.Items()[0], 0) else {
        p.Check(false)
        return
    }
    s_inst := w.AllocOldNativeInstance(ids.Items()[1], 0) else {
        p.Check(false)
        return
    }
    o_inst := w.AllocOldNativeInstance(ids.Items()[2], 0) else {
        p.Check(false)
        return
    }
    p.Check(w.NativeSetSlot(b_inst, 0, word.BoxInt32(1)))
    p.Check(w.NativeSetSlot(b_inst, 1, word.BoxInt32(5)))
    p.Check(w.NativeSetSlot(s_inst, 0, word.BoxInt32(10)))
    p.Check(w.NativeSetSlot(s_inst, 1, word.BoxInt32(7)))
    w.SetGlobal("bInst", b_inst) else {
        p.Check(false)
        return
    }
    w.SetGlobal("sInst", s_inst) else {
        p.Check(false)
        return
    }
    w.SetGlobal("oInst", o_inst) else {
        p.Check(false)
        return
    }

    _ = W1b2EvalOk(w, "d2_def.js", """
        function hotBrandStep(x) {
            x.count = 0;
            var acc = 0;
            for (var i = 0; i < 64; i++) {
                var c = x.count;
                x.count = (c + 1) | 0;
                acc = (acc + x.count + x.tag) | 0;
            }
            return acc;
        }
        // Warm up into Helios O2.
        var warmOut = 0;
        for (var k = 0; k < 500; k++) {
            warmOut = hotBrandStep(bInst);
        }
    """) else {
        p.Check(false)
        return
    }

    ts0 := w.TierStats() else {
        p.Check(false)
        return
    }
    slow0 := w.BrandSlotSlowCalls()
    if Target.arch == Arch.X64 {
        p.Check(ts0.helios_entries > 0)
    }

    v_steady := W1b2EvalOk(w, "d2_steady.js", """
        var sum = 0;
        for (var k = 0; k < 100; k++) {
            sum = (sum + hotBrandStep(bInst)) | 0;
        }
        sum;
    """) else {
        p.Check(false)
        return
    }
    ts1 := w.TierStats() else {
        p.Check(false)
        return
    }
    slow1 := w.BrandSlotSlowCalls()
    // Each hotBrandStep: sum_{i=1..64} (i + 5) = 2080 + 320 = 2400; 100 * 2400 = 240000.
    p.Check(v_steady == word.BoxInt32(240000))
    if Target.arch == Arch.X64 {
        p.Check(ts1.helios_entries > ts0.helios_entries)
        p.Check(ts1.exit_calls == ts0.exit_calls)
        // ZERO slow host getter/setter calls during steady-state O2 execution!
        p.Check(slow1 == slow0)
    }

    // Deopt soundness 1: subclass instance accepted, unrelated class & plain object inheriting W1b2Base.prototype throw TypeError.
    v_sub := W1b2EvalOk(w, "d2_sub.js", "hotBrandStep(sInst);") else {
        p.Check(false)
        return
    }
    // sum_{i=1..64} (i + 7) = 2080 + 448 = 2528.
    p.Check(v_sub == word.BoxInt32(2528))

    v_err := W1b2EvalOk(w, "d2_err.js", """
        var errs = 0;
        Object.setPrototypeOf(oInst, W1b2Base.prototype);
        var fake = Object.create(W1b2Base.prototype);
        try { hotBrandStep(oInst); } catch (e) { if (e instanceof TypeError) errs++; }
        try { hotBrandStep(fake); } catch (e) { if (e instanceof TypeError) errs++; }
        errs;
    """) else {
        p.Check(false)
        return
    }
    p.Check(v_err == word.BoxInt32(2))

    // Deopt soundness 2: mutating prototype getter invalidates VC4 and changes observable behavior immediately.
    v_mut := W1b2EvalOk(w, "d2_mut.js", """
        Object.defineProperty(W1b2Base.prototype, "count", {
            get: function() { return 100; },
            set: function(v) {},
            configurable: true,
        });
        hotBrandStep(bInst);
    """) else {
        p.Check(false)
        return
    }
    // Each of 64 iterations adds (100 + 5) = 105 -> 64 * 105 = 6720.
    p.Check(v_mut == word.BoxInt32(6720))

    hv := w.VerifyHeap() else { 1 }
    p.Check(hv == 0)
}

test "Wave 1B.2 D2: Live Helios O2 BrandSlot inline accessors (0 slow calls + deopt soundness)" (sys: &System) {
    Assert(W1b2RunSimple(sys, halo.StressVerifyHeap, BodyWave1b2D2BrandSlot))
}

// ===========================================================================
// Deliverable 3: Live Helios O2 `fast_ok` host calls (zero VmStack + has_this + throw)
// ===========================================================================

W1b2FastAddSlow(env: mut runtime.Env, fp: u64): word.Value {
    a := BlockingEvalI32(env, fp, 0)
    if word.IsSentinel(a.sent) {
        return a.sent
    }
    b := BlockingEvalI32(env, fp, 1)
    if word.IsSentinel(b.sent) {
        return b.sent
    }
    return word.BoxInt32(a.val +% b.val)
}

W1b2FastAddFast(env: mut runtime.Env, this_val: u64, args: []u64): u64 {
    _ = env
    _ = this_val
    return word.BoxInt32(SyncFastI32(args[0]) +% SyncFastI32(args[1]))
}

W1b2FastStrLenSlow(env: mut runtime.Env, fp: u64): word.Value {
    t := runtime.Reserve(env, fp, 1, 1) else { return word.Exc }
    defer runtime.Release(env, t)
    st := BlockingEvalStrToTemp(env, fp, 0, &t, 0)
    if word.IsSentinel(st) {
        return st
    }
    var ar := env.scratch.Sub() else {
        return BlockingThrowRangeError(env, "scratch failed")
    }
    defer ar.Free()
    s := SyncDecodeStrFromTempDisjoint(env.s.c, &*env.s.bt, &*env.vs, &ar, &t, 0, false) else {
        return BlockingThrowRangeError(env, "decode failed")
    }
    return word.BoxInt32(Cast[i32](s.Len()))
}

W1b2FastStrLenFast(env: mut runtime.Env, this_val: u64, args: []u64): u64 {
    _ = this_val
    fl := SyncFastFlattenStr(env, args[0]) else {
        return BlockingThrowRangeError(env, "flatten failed")
    }
    var ar := env.scratch.Sub() else {
        return BlockingThrowRangeError(env, "scratch failed")
    }
    defer ar.Free()
    s := SyncFastDecodeFlatStr(env.s.c, &*env.s.bt, &ar, fl, false) else {
        return BlockingThrowRangeError(env, "decode failed")
    }
    return word.BoxInt32(Cast[i32](s.Len()))
}

W1b2FastDivSlow(env: mut runtime.Env, fp: u64): word.Value {
    a := BlockingEvalI32(env, fp, 0)
    if word.IsSentinel(a.sent) {
        return a.sent
    }
    b := BlockingEvalI32(env, fp, 1)
    if word.IsSentinel(b.sent) {
        return b.sent
    }
    if b.val == 0 {
        return SyncThrow(env, runtime.ErrorKind.RangeError, "divide by zero")
    }
    return word.BoxInt32(a.val / b.val)
}

W1b2FastDivFast(env: mut runtime.Env, this_val: u64, args: []u64): u64 {
    _ = this_val
    a := SyncFastI32(args[0])
    b := SyncFastI32(args[1])
    if b == 0 {
        return SyncThrow(env, runtime.ErrorKind.RangeError, "divide by zero")
    }
    return word.BoxInt32(a / b)
}

W1b2FastNonThrowOomSlow(env: mut runtime.Env, fp: u64): word.Value {
    t := runtime.Reserve(env, fp, 1, 1) else { return word.Exc }
    defer runtime.Release(env, t)
    st := BlockingEvalStrToTemp(env, fp, 0, &t, 0)
    if word.IsSentinel(st) {
        return st
    }
    var ar := env.scratch.Sub() else {
        return BlockingThrowRangeError(env, "scratch failed")
    }
    defer ar.Free()
    s := SyncDecodeStrFromTempDisjoint(env.s.c, &*env.s.bt, &*env.vs, &ar, &t, 0, false) else {
        return BlockingThrowRangeError(env, "decode failed")
    }
    if s == "__oom__" {
        return BlockingThrowRangeError(env, "simulated rope flatten OOM")
    }
    return word.BoxInt32(Cast[i32](s.Len()))
}

W1b2FastNonThrowOomFast(env: mut runtime.Env, this_val: u64, args: []u64): u64 {
    _ = this_val
    fl := SyncFastFlattenStr(env, args[0]) else {
        return BlockingThrowRangeError(env, "flatten failed")
    }
    var ar := env.scratch.Sub() else {
        return BlockingThrowRangeError(env, "scratch failed")
    }
    defer ar.Free()
    s := SyncFastDecodeFlatStr(env.s.c, &*env.s.bt, &ar, fl, false) else {
        return BlockingThrowRangeError(env, "decode failed")
    }
    if s == "__oom__" {
        return BlockingThrowRangeError(env, "simulated rope flatten OOM")
    }
    return word.BoxInt32(Cast[i32](s.Len()))
}

view struct W1b2HostFastCase {
    a: &Arena
    probe: &O13Probe
}

W1b2HostFastEngineBody(e: mut Engine, sc: &Scope, c: &W1b2HostFastCase into sc) {
    _ = sc
    var cl := e.NewCluster(c.a, ClusterOptions.Default()) else {
        c.probe.Check(false)
        return
    }
    add_desc := MakeSyncHostFnDesc("w1b2FastAdd", 2, false, false, false, true)
    str_desc := MakeSyncHostFnDesc("w1b2FastStrLen", 1, false, false, false, false)
    div_desc := MakeSyncHostFnDesc("w1b2FastDiv", 2, true, false, false, false)
    oom_desc := MakeSyncHostFnDesc("w1b2FastNonThrowOom", 1, false, false, false, false)
    add_guards := W1b2HostArgNum | (W1b2HostArgNum << runtime.HostFastArgGuardBits)
    str_guards := W1b2HostArgStr
    div_guards := W1b2HostArgNum | (W1b2HostArgNum << runtime.HostFastArgGuardBits)
    c.probe.Check(cl.RegisterHostFunction(MakeSyncHostFnBindingFast(add_desc, W1b2FastAddSlow, some(W1b2FastAddFast), add_guards)))
    c.probe.Check(cl.RegisterHostFunction(MakeSyncHostFnBindingFast(str_desc, W1b2FastStrLenSlow, some(W1b2FastStrLenFast), str_guards)))
    c.probe.Check(cl.RegisterHostFunction(MakeSyncHostFnBindingFast(div_desc, W1b2FastDivSlow, some(W1b2FastDivFast), div_guards)))
    c.probe.Check(cl.RegisterHostFunction(MakeSyncHostFnBindingFast(oom_desc, W1b2FastNonThrowOomSlow, some(W1b2FastNonThrowOomFast), str_guards)))
    var p := c.probe
    census := cl.Enter(&*e, c.a, some(21), mut p, BodyWave1b2D3HostFast) else {
        c.probe.Check(false)
        cl.Close(e)
        return
    }
    c.probe.census_blocks.Store(census.leaked_blocks, atomic.Relaxed)
    cl.Close(e)
}

BodyWave1b2D3HostFast(w: mut Inside, p_ref: mut &O13Probe) {
    p := *p_ref
    _ = W1b2EvalOk(w, "d3_def.js", """
        function Box() {}
        Box.prototype.add = w1b2FastAdd;
        Box.prototype.strLen = w1b2FastStrLen;
        var bx = new Box();

        function hotDirect(n) {
            var s = 0;
            for (var i = 0; i < n; i++) {
                s = w1b2FastAdd(s, 3);
            }
            return s;
        }
        function hotMethod(b, n) {
            var s = 0;
            for (var i = 0; i < n; i++) {
                s = b.add(s, 5);
            }
            return s;
        }
        function hotMethodAddOne(b, x, y) {
            return b.add(x, y);
        }
        function hotMethodStrLenOne(b, s) {
            return b.strLen(s);
        }
        function hotStr(n) {
            var s = 0;
            for (var i = 0; i < n; i++) {
                s = (s + w1b2FastStrLen("velox")) | 0;
            }
            return s;
        }
        function hotDiv(a, b) {
            return w1b2FastDiv(a, b);
        }
        function hotAddOne(x, y) {
            return w1b2FastAdd(x, y);
        }
        function hotNonThrowOom(s) {
            return w1b2FastNonThrowOom(s);
        }
        // Warm all functions into Helios O2.
        for (var k = 0; k < 2500; k++) {
            hotDirect(40);
            hotMethod(bx, 40);
            hotMethodAddOne(bx, 10, 20);
            hotMethodStrLenOne(bx, "velox");
            hotStr(40);
            hotDiv(40, 5);
            hotAddOne(10, 20);
            hotNonThrowOom("ok");
        }
    """) else {
        p.Check(false)
        return
    }

    ts0 := w.TierStats() else {
        p.Check(false)
        return
    }
    hf0 := w.HostFastCalls()
    if Target.arch == Arch.X64 {
        p.Check(ts0.helios_fns > 0)
    }

    v_res := W1b2EvalOk(w, "d3_run.js", """
        var r1 = hotDirect(500);
        var r2 = hotMethod(bx, 500);
        var r3 = hotStr(500);
        var r4 = 0;
        for (var k = 0; k < 200; k++) r4 = (r4 + hotDiv(40, 5)) | 0;
        r1 + r2 + r3 + r4;
    """) else {
        p.Check(false)
        return
    }
    ts1 := w.TierStats() else {
        p.Check(false)
        return
    }
    hf1 := w.HostFastCalls()
    // r1=1500, r2=2500, r3=2500, r4=1600 -> total 8100; direct zero-VmStack host_fast_calls >= 1500!
    p.Check(v_res == word.BoxInt32(8100))
    if Target.arch == Arch.X64 {
        p.Check(ts1.helios_entries > ts0.helios_entries)
        p.Check(ts1.exit_calls == ts0.exit_calls)
        p.Check(hf1 -% hf0 >= 1500)
    }

    // Coercion deopt soundness: object with valueOf() deopts CheckTag(Number) cleanly and invokes valueOf().
    v_coerce := W1b2EvalOk(w, "d3_coerce.js", "hotAddOne({ valueOf: function() { return 40; } }, 2);") else {
        p.Check(false)
        return
    }
    p.Check(v_coerce == word.BoxInt32(42))

    // Throwing fast_ok host function propagates RangeError cleanly out of Helios O2!
    v_throw := W1b2EvalOk(w, "d3_throw.js", """
        var caught = 0;
        try {
            hotDiv(10, 0);
        } catch (e) {
            if (e instanceof RangeError) caught = 1;
        }
        caught;
    """) else {
        p.Check(false)
        return
    }
    p.Check(v_throw == word.BoxInt32(1))

    // B-1 regression: has_this == true method calls MUST enforce arg_guards (valueOf, Symbol TypeError, non-string coercion)!
    v_method_guard := W1b2EvalOk(w, "d3_method_guard.js", """
        var rVal = hotMethodAddOne(bx, { valueOf: function() { return 40; } }, 2);
        var symThrew = 0;
        try {
            hotMethodAddOne(bx, Symbol(), 2);
        } catch (e) {
            if (e instanceof TypeError) symThrew = 1;
        }
        var rNumStr = hotMethodStrLenOne(bx, 123);
        (rVal === 42 && symThrew === 1 && rNumStr === 3) ? 1 : 0;
    """) else {
        p.Check(false)
        return
    }
    p.Check(v_method_guard == word.BoxInt32(1))

    // B-2 regression: non-throwing (`may_throw == false`) fast_ok str function returning word.Exc on OOM MUST NOT escape sentinel bits!
    v_oom_throw := W1b2EvalOk(w, "d3_nonthrow_oom.js", """
        var caught = 0;
        try {
            var escaped = hotNonThrowOom("__oom__");
            if (escaped !== undefined) caught = -1;
        } catch (e) {
            if (e instanceof RangeError) caught = 1;
        }
        caught;
    """) else {
        p.Check(false)
        return
    }
    p.Check(v_oom_throw == word.BoxInt32(1))

    hv := w.VerifyHeap() else { 1 }
    p.Check(hv == 0)
}

test "Wave 1B.2 D3: Live Helios O2 fast_ok host calls, has_this methods, coercion deopt, and throw propagation" (sys: &System) {
    probe := W1b2NewProbe()
    c := W1b2HostFastCase(a: sys.arena, probe: &probe)
    var opts := Options.Default()
    opts.checks.stress = halo.StressVerifyHeap
    Run[&W1b2HostFastCase](sys.arena, sys.io, opts, &c, W1b2HostFastEngineBody) else {
        Assert(false)
        return
    }
    Assert(probe.Passed() && probe.census_blocks.Load(atomic.Relaxed) == 0)
}

// ===========================================================================
// Deliverable 4: Live Helios O2 `CreateClosure` promotion under GC stress
// ===========================================================================

BodyWave1b2D4CreateClosure(w: mut Inside, p_ref: mut &O13Probe) {
    p := *p_ref
    _ = W1b2EvalOk(w, "d4_def.js", """
        function makeCounter(seed, mult) {
            let acc = seed;
            const factor = mult;
            function inc(step) {
                acc = (acc + step * factor) | 0;
                return acc;
            }
            function makeNested(bias) {
                return function(extra) {
                    acc = (acc + bias + extra * factor) | 0;
                    return acc;
                };
            }
            return { inc: inc, makeNested: makeNested };
        }
        // Warm up makeCounter and makeNested into Helios O2.
        for (var i = 0; i < 3500; i++) {
            var c = makeCounter(i, 2);
            var n = c.makeNested(3);
            c.inc(1);
            n(4);
        }
    """) else {
        p.Check(false)
        return
    }

    ts0 := w.TierStats() else {
        p.Check(false)
        return
    }
    if Target.arch == Arch.X64 {
        p.Check(ts0.helios_fns > 0)
    }

    // Exercise closure creation + captured cell mutations + nested ParentCapture closures under moving-GC stress!
    saved_stress := w.env.s.agent_cx.stress
    SetTestStress(w, halo.StressGcEveryN | halo.StressEvacuateAll | halo.StressVerifyHeap)
    v_res := W1b2EvalOk(w, "d4_stress.js", """
        var total = 0;
        for (var i = 0; i < 80; i++) {
            var c = makeCounter(i, 3);
            var a = c.inc(2);           // i + 6
            var nest = c.makeNested(5);
            var b = nest(4);            // (i + 6) + 5 + 12 = i + 23
            var d = c.inc(1);           // (i + 23) + 3 = i + 26
            total = (total + a + b + d) | 0;
        }
        total;
    """) else {
        SetTestStress(w, saved_stress)
        p.Check(false)
        return
    }
    SetTestStress(w, saved_stress)

    ts1 := w.TierStats() else {
        p.Check(false)
        return
    }
    // sum_{i=0..79} (3*i + 55) = 3*(79*80/2) + 80*55 = 9480 + 4400 = 13880.
    p.Check(v_res == word.BoxInt32(13880))
    if Target.arch == Arch.X64 {
        p.Check(ts1.helios_entries > ts0.helios_entries)
    }

    hv := w.VerifyHeap() else { 1 }
    p.Check(hv == 0)
}

test "Wave 1B.2 D4: Live Helios O2 CreateClosure promotion (ParentReg/ParentCell/ParentCapture) under GC stress" (sys: &System) {
    Assert(W1b2RunSimple(sys, halo.StressVerifyHeap, BodyWave1b2D4CreateClosure))
}

// ===========================================================================
// Deliverable 5: Live Helios O2 unshared `ArrayBuffer` TypedArray lowering
// ===========================================================================

BodyWave1b2D5UnsharedTypedArray(w: mut Inside, p_ref: mut &O13Probe) {
    p := *p_ref
    _ = W1b2EvalOk(w, "d5_def.js", """
        var abU8 = new ArrayBuffer(128);
        var u8Full = new Uint8Array(abU8);
        var abU8Sub = new ArrayBuffer(128);
        var u8SubBacking = new Uint8Array(abU8Sub);
        var u8Sub = new Uint8Array(abU8Sub, 16, 64);
        var abI32 = new ArrayBuffer(256);
        var i32View = new Int32Array(abI32);
        var abF64 = new ArrayBuffer(256);
        var f64View = new Float64Array(abF64);
        for (var k = 0; k < 64; k++) {
            u8Full[k] = k & 255;
            u8Sub[k] = (k + 3) & 255;
            i32View[k] = k * 7 - 100;
        }
        for (var k = 0; k < 32; k++) {
            f64View[k] = k * 1.5 + 0.25;
        }

        function sumWriteU8(a) {
            var s = 0;
            for (var i = 0; i < a.length; i++) {
                var v = a[i];
                a[i] = (v + 1) & 255;
                s = (s + a[i]) | 0;
            }
            return s;
        }
        function sumWriteU8Sub(a) {
            var s = 0;
            for (var i = 0; i < a.length; i++) {
                var v = a[i];
                a[i] = (v + 2) & 255;
                s = (s + a[i]) | 0;
            }
            return s;
        }
        function sumWriteI32(a) {
            var s = 0;
            for (var i = 0; i < a.length; i++) {
                a[i] = (a[i] + 3) | 0;
                s = (s + a[i]) | 0;
            }
            return s;
        }
        function sumWriteF64(a) {
            var s = 0.0;
            for (var i = 0; i < a.length; i++) {
                a[i] = a[i] + 0.5;
                s = s + a[i];
            }
            return s;
        }
        function readI32At(a, i) {
            return a[i];
        }
        function writeI32At(a, i, v) {
            a[i] = v;
        }

        // Warm up into Helios O2.
        for (var r = 0; r < 2500; r++) {
            if (r < 600) {
                sumWriteU8(u8Full);
                sumWriteU8Sub(u8Sub);
                sumWriteI32(i32View);
                sumWriteF64(f64View);
            }
            readI32At(i32View, 0);
            writeI32At(i32View, 1, 123);
        }
    """) else {
        p.Check(false)
        return
    }

    _ = W1b2EvalOk(w, "d5_reset.js", """
        for (var k = 0; k < 128; k++) u8Full[k] = k & 63;
        for (var k = 0; k < 64; k++) u8Sub[k] = k;
        for (var k = 0; k < 64; k++) i32View[k] = k;
        for (var k = 0; k < 32; k++) f64View[k] = k * 2.0;
    """) else {
        p.Check(false)
        return
    }

    ts0 := w.TierStats() else {
        p.Check(false)
        return
    }
    if Target.arch == Arch.X64 {
        p.Check(ts0.helios_fns > 0)
    }

    // Verify RayIcCache.keyed captured monomorphic unshared ArrayBuffer shape feedback!
    var found_ab_site := false
    for site in w.env.jobs.ray_ic.keyed.Items() {
        if !site.megamorphic && site.count == 1 && site.buf_shape_id != 0 {
            found_ab_site = true
            break
        }
    }
    p.Check(found_ab_site)

    // Deterministic steady-state check on fresh known values in Helios O2 (no top-level loops -> Ray enters Helios O2!).
    v_steady := W1b2EvalOk(w, "d5_steady.js", """
        var outU8 = sumWriteU8(u8Full);
        var outSub = sumWriteU8Sub(u8Sub);
        // Check sub-view actually mutated abU8Sub at byteOffset 16!
        var subOffCheck = (u8SubBacking[16] === 2 && u8SubBacking[17] === 3) ? 1 : 0;
        var outI32 = sumWriteI32(i32View);
        var outF64 = sumWriteF64(f64View);
        var rCheck = readI32At(i32View, 5);

        // outU8: 2 * sum_{0..63}(k+1) = 2 * 2080 = 4160
        // outSub: sum_{0..63}(k+2) = 2016 + 128 = 2144
        // outI32: sum_{0..63}(k+3) = 2016 + 192 = 2208
        // outF64: sum_{0..31}(2*k + 0.5) = 992 + 16 = 1008
        // rCheck: i32View[5] == 5 + 3 == 8
        (outU8 === 4160 && outSub === 2144 && subOffCheck === 1 && outI32 === 2208 && outF64 === 1008 && rCheck === 8) ? 1 : 0;
    """) else {
        p.Check(false)
        return
    }
    p.Check(v_steady == word.BoxInt32(1))

    ts1 := w.TierStats() else {
        p.Check(false)
        return
    }
    if Target.arch == Arch.X64 {
        p.Check(ts1.helios_entries > ts0.helios_entries)
        p.Check(ts1.exit_calls == ts0.exit_calls)
    }

    // Detachment deopt soundness: detach abI32 via `abI32.transfer()` and verify O2-compiled functions deopt cleanly!
    v_detach := W1b2EvalOk(w, "d5_detach.js", """
        var beforeVal = readI32At(i32View, 5);
        var moved = abI32.transfer();
        var afterRead = readI32At(i32View, 5);
        writeI32At(i32View, 5, 999);
        var movedView = new Int32Array(moved);
        (beforeVal === 8 && afterRead === undefined && movedView[5] === 8) ? 1 : 0;
    """) else {
        p.Check(false)
        return
    }
    p.Check(v_detach == word.BoxInt32(1))

    hv := w.VerifyHeap() else { 1 }
    p.Check(hv == 0)
}

test "Wave 1B.2 D5: Live Helios O2 unshared ArrayBuffer TypedArray lowering (Uint8/sub-view/Int32/Float64 + detach deopt)" (sys: &System) {
    Assert(W1b2RunSimple(sys, halo.StressVerifyHeap, BodyWave1b2D5UnsharedTypedArray))
}
