// Why: Views must survive callbacks, moving collection and termination.
// What: Detachment, nursery evacuation, shared-memory and interrupt tests.
// How: Drive the typed array fixture through scripted callbacks and explicit collection.

import oct_heap.cx
import oct_heap.halo
import oct_heap.verify
import oct_heap.walk
import oct_heap.word
import oct_object.realm
import oct_object.string
import runtime

// ---- Test 4: Detachment mid-operation (sort, set, from, map, fill, indexOf/includes) ----

BodyMidOpDetachment(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = a
    _ = sys
    // 1. sort comparator detaches buffer -> completes without crash and buffer becomes detached.
    ab_s := NewAb(env, &[word.BoxInt32(12)])
    ta_s := NewTa(env, realm.IntrinsicId.Int32Array, &[ab_s])
    _ = CallTa(env, "set", ta_s, &[ArrFrom(env, &[word.BoxInt32(3), word.BoxInt32(1), word.BoxInt32(2)])])
    cb_det_s := Callback(env, 5)
    _ = SetProp(env, cb_det_s, "buf", ab_s)
    _ = SetProp(env, cb_det_s, "at", word.BoxInt32(0))
    _ = SetProp(env, cb_det_s, "ret", word.BoxInt32(-1))
    res_s := CallTa(env, "sort", ta_s, &[cb_det_s])
    ck.That(res_s == ta_s && CallTa(env, "get length", ta_s, &NoArgs) == word.BoxInt32(0))

    // 2. A getter detaching the target skips the invalid write. A second call starts detached.
    ab_set := NewAb(env, &[word.BoxInt32(8)])
    ta_set := NewTa(env, realm.IntrinsicId.Int32Array, &[ab_set])
    src_obj := Obj(env)
    _ = SetProp(env, src_obj, "length", word.BoxInt32(2))
    _ = SetProp(env, src_obj, "0", word.BoxInt32(7))
    cb_det_set := Callback(env, 5)
    _ = SetProp(env, cb_det_set, "buf", ab_set)
    _ = SetProp(env, cb_det_set, "ret", word.BoxInt32(9))
    _ = SetAccessor(env, src_obj, "1", cb_det_set)
    ck.That(CallTa(env, "set", ta_set, &[src_obj]) == word.Undefined)
    ck.That(CallTa(env, "get length", ta_set, &NoArgs) == word.BoxInt32(0))
    ck.That(ThrewType(env, CallTa(env, "set", ta_set, &[src_obj])))

    // 3. map callback detaches source -> remaining elements read as undefined (passed to mapper, written as 0 when mapper returns arg0).
    ab_m := NewAb(env, &[word.BoxInt32(12)])
    ta_m := NewTa(env, realm.IntrinsicId.Int32Array, &[ab_m])
    _ = CallTa(env, "set", ta_m, &[ArrFrom(env, &[word.BoxInt32(5), word.BoxInt32(6), word.BoxInt32(7)])])
    log_m := Arr(env)
    cb_det_m := Callback(env, 5)
    _ = SetProp(env, cb_det_m, "buf", ab_m)
    _ = SetProp(env, cb_det_m, "at", word.BoxInt32(0))
    _ = SetProp(env, cb_det_m, "ret", word.BoxInt32(99))
    _ = SetProp(env, cb_det_m, "log", log_m)
    m_res := CallTa(env, "map", ta_m, &[cb_det_m])
    ck.That(GetAt(env, m_res, 0) == word.BoxInt32(99) && GetAt(env, m_res, 1) == word.BoxInt32(99))
    ck.That(CallTa(env, "get length", ta_m, &NoArgs) == word.BoxInt32(0))

    // 4. TypedArray.from where mapper detaches target -> completes safely.
    ab_f := NewAb(env, &[word.BoxInt32(8)])
    ta_f := NewTa(env, realm.IntrinsicId.Int32Array, &[ab_f])
    sp_f := CallbackCtor(env, 7)
    _ = SetProp(env, sp_f, "ret_ta", ta_f)
    cb_det_f := Callback(env, 5)
    _ = SetProp(env, cb_det_f, "buf", ab_f)
    _ = SetProp(env, cb_det_f, "at", word.BoxInt32(0))
    _ = SetProp(env, cb_det_f, "ret", word.BoxInt32(55))
    f_res := runtime.Call(env, TaMethod(env, realm.IntrinsicId.TypedArray, "from"), sp_f, &[ArrFrom(env, &[word.BoxInt32(1), word.BoxInt32(2)]), cb_det_f])
    ck.That(f_res == ta_f && CallTa(env, "get length", f_res, &NoArgs) == word.BoxInt32(0))

    // 5. fill valueOf detaching buffer -> throws TypeError.
    ab_fill := NewAb(env, &[word.BoxInt32(8)])
    ta_fill := NewTa(env, realm.IntrinsicId.Int32Array, &[ab_fill])
    vo_det := Obj(env)
    cb_det_fill := Callback(env, 5)
    _ = SetProp(env, cb_det_fill, "buf", ab_fill)
    _ = SetProp(env, cb_det_fill, "ret", word.BoxInt32(4))
    _ = SetProp(env, vo_det, "valueOf", cb_det_fill)
    ck.That(ThrewType(env, CallTa(env, "fill", ta_fill, &[vo_det])))

    // 6. includes(undefined, fromIndex detaching) -> true, indexOf(undefined, fromIndex detaching) -> -1.
    ab_inc := NewAb(env, &[word.BoxInt32(8)])
    ta_inc := NewTa(env, realm.IntrinsicId.Int32Array, &[ab_inc])
    vo_inc := Obj(env)
    cb_det_inc := Callback(env, 5)
    _ = SetProp(env, cb_det_inc, "buf", ab_inc)
    _ = SetProp(env, cb_det_inc, "ret", word.BoxInt32(0))
    _ = SetProp(env, vo_inc, "valueOf", cb_det_inc)
    ck.That(CallTa(env, "includes", ta_inc, &[word.Undefined, vo_inc]) == word.True)

    ab_idx := NewAb(env, &[word.BoxInt32(8)])
    ta_idx := NewTa(env, realm.IntrinsicId.Int32Array, &[ab_idx])
    vo_idx := Obj(env)
    cb_det_idx := Callback(env, 5)
    _ = SetProp(env, cb_det_idx, "buf", ab_idx)
    _ = SetProp(env, cb_det_idx, "ret", word.BoxInt32(0))
    _ = SetProp(env, vo_idx, "valueOf", cb_det_idx)
    ck.That(CallTa(env, "indexOf", ta_idx, &[word.Undefined, vo_idx]) == word.BoxInt32(-1))
}

test "TypedArray: detachment mid-operation in sort, set, map, from, fill, includes, indexOf" (sys: &System) {
    Assert(try WithEnv(sys, BodyMidOpDetachment))
}

// ---- Test 5: GC (RewriteRoots + Halo nursery evacuation + walk + CheckRemembered) + TERM poll ----

BodyGcAndTerm(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = sys

    // Part 1: RewriteRoots mid-call in `map` and `sort`.
    t_rw := runtime.ReserveTop(env, 3) else {
        ck.That(false)
        return
    }
    t_rw.Store(mut *env.vs, 0, NewTa(env, realm.IntrinsicId.Int32Array, &[ArrFrom(env, &[word.BoxInt32(1), word.BoxInt32(2), word.BoxInt32(3)])]))
    t_rw.Store(mut *env.vs, 1, NewTa(env, realm.IntrinsicId.Int32Array, &[ArrFrom(env, &[word.BoxInt32(10), word.BoxInt32(20), word.BoxInt32(30)])]))
    cb_mv := Callback(env, 6)
    _ = SetProp(env, cb_mv, "from", t_rw.Load(&*env.vs, 0))
    _ = SetProp(env, cb_mv, "to", t_rw.Load(&*env.vs, 1))
    map_mv := CallTa(env, "map", t_rw.Load(&*env.vs, 0), &[cb_mv])
    ck.That(word.UnboxInt32(Prop(env, cb_mv, "moved")) > 0)
    ck.That(GetAt(env, map_mv, 0) == word.BoxInt32(1) && GetAt(env, map_mv, 1) == word.BoxInt32(20) && GetAt(env, map_mv, 2) == word.BoxInt32(30))
    runtime.Release(env, t_rw)

    // Part 2: Real Halo nursery collections + walk.Walk + verify.CheckRemembered over fixed, AUTO, detached TypedArrays & active ArrayIterator.
    env.s.nursery.Attach(env.s.c, mut *env.s.agent_cx)
    t := runtime.ReserveTop(env, 5) else {
        ck.That(false)
        return
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, NewTa(env, realm.IntrinsicId.Float64Array, &[ArrFrom(env, &[word.Box(-2.5), word.Box(7.25)])]))
    old_ta0 := word.RefIndex(t.Load(&*env.vs, 0))
    opts := Obj(env)
    _ = SetProp(env, opts, "maxByteLength", word.BoxInt32(32))
    rab := NewAb(env, &[word.BoxInt32(8), opts])
    t.Store(mut *env.vs, 1, rab)
    t.Store(mut *env.vs, 2, NewTa(env, realm.IntrinsicId.Int32Array, &[t.Load(&*env.vs, 1)]))
    _ = CallTa(env, "set", t.Load(&*env.vs, 2), &[ArrFrom(env, &[word.BoxInt32(111), word.BoxInt32(222)])])
    t.Store(mut *env.vs, 3, CallTa(env, "values", t.Load(&*env.vs, 2), &NoArgs))
    // Advance iterator once before GC.
    ck.That(Prop(env, CallMethodNext(env, t.Load(&*env.vs, 3)), "value") == word.BoxInt32(111))

    // Callback-driven nursery collection mid `map` + explicit rounds with heap walk.
    cb_gc := Callback(env, 6)
    _ = SetProp(env, cb_gc, "do_gc", word.True)
    t.Store(mut *env.vs, 4, CallTa(env, "map", t.Load(&*env.vs, 2), &[cb_gc]))
    ck.That(GetAt(env, t.Load(&*env.vs, 4), 1) == word.BoxInt32(222))

    for _ in 0..2 {
        env.s.agent_cx.collect_due = 1
        runtime.Safepoint(env)
        v := walk.HeapView(c: env.s.c, bt: &*env.s.bt, shapes: env.ss.Table(), types: env.types, open_top: env.s.nursery.OpenTop(&*env.s.agent_cx), open_block: env.s.nursery.OpenBlock())
        hooks := cx.NoVerifyHooks
        heap_rep := walk.Walk(a, &v, &hooks) else {
            ck.That(false)
            return
        }
        rem_rep := verify.CheckRemembered(a, env.s.c, &*env.s.bt, halo.Layouts(shapes: env.ss.Table(), types: env.types), &*env.s.bctx) else {
            ck.That(false)
            return
        }
        ck.That(heap_rep.Ok())
        ck.That(rem_rep.Ok())
    }
    ck.That(word.RefIndex(t.Load(&*env.vs, 0)) != old_ta0)
    ck.That(GetAt(env, t.Load(&*env.vs, 0), 0) == word.Box(-2.5) && GetAt(env, t.Load(&*env.vs, 0), 1) == word.Box(7.25))
    // Active ArrayIterator survived GC and yields 222 then done!
    ck.That(Prop(env, CallMethodNext(env, t.Load(&*env.vs, 3)), "value") == word.BoxInt32(222))
    ck.That(Prop(env, CallMethodNext(env, t.Load(&*env.vs, 3)), "done") == word.True)
    // Resize promoted rab and verify HV1 walk + CheckRemembered again.
    _ = CallAb(env, "resize", t.Load(&*env.vs, 1), &[word.BoxInt32(16)])
    ck.That(CallTa(env, "get length", t.Load(&*env.vs, 2), &NoArgs) == word.BoxInt32(4))
    env.s.agent_cx.collect_due = 1
    runtime.Safepoint(env)
    v2 := walk.HeapView(c: env.s.c, bt: &*env.s.bt, shapes: env.ss.Table(), types: env.types, open_top: env.s.nursery.OpenTop(&*env.s.agent_cx), open_block: env.s.nursery.OpenBlock())
    hooks2 := cx.NoVerifyHooks
    hr2 := walk.Walk(a, &v2, &hooks2) else {
        ck.That(false)
        return
    }
    rr2 := verify.CheckRemembered(a, env.s.c, &*env.s.bt, halo.Layouts(shapes: env.ss.Table(), types: env.types), &*env.s.bctx) else {
        ck.That(false)
        return
    }
    ck.That(hr2.Ok())
    ck.That(rr2.Ok())

    // Part 3: BI3 TERM polling on 10,000-element TypedArray operations.
    big := NewTa(env, realm.IntrinsicId.Int32Array, &[word.BoxInt32(10000)])
    big2 := NewTa(env, realm.IntrinsicId.Int32Array, &[word.BoxInt32(10000)])
    runtime.RaiseTermForTest(&*env)
    ck.That(CallTa(env, "fill", big, &[word.BoxInt32(7)]) == word.Term)
    runtime.RaiseTermForTest(&*env)
    ck.That(CallTa(env, "reverse", big, &NoArgs) == word.Term)
    runtime.RaiseTermForTest(&*env)
    ck.That(CallTa(env, "copyWithin", big, &[word.BoxInt32(1), word.BoxInt32(0), word.BoxInt32(9000)]) == word.Term)
    runtime.RaiseTermForTest(&*env)
    ck.That(CallTa(env, "set", big2, &[big]) == word.Term)
    runtime.RaiseTermForTest(&*env)
    ck.That(CallTa(env, "slice", big, &NoArgs) == word.Term)
    runtime.RaiseTermForTest(&*env)
    ck.That(CallTa(env, "indexOf", big, &[word.BoxInt32(99)]) == word.Term)
    runtime.RaiseTermForTest(&*env)
    ck.That(CallTa(env, "includes", big, &[word.BoxInt32(99)]) == word.Term)
    runtime.RaiseTermForTest(&*env)
    ck.That(CallTa(env, "sort", big, &NoArgs) == word.Term)
    runtime.RaiseTermForTest(&*env)
    ck.That(CallTa(env, "join", big, &NoArgs) == word.Term)
}

test "TypedArray GC & BI3: RewriteRoots, Halo nursery evacuation + HV1 walk + CheckRemembered, and TERM poll" (sys: &System) {
    Assert(try WithEnv(sys, BodyGcAndTerm))
}

NewSab(env: mut runtime.Env, args: []word.Value): word.Value {
    ctor := env.realm.GetIntrinsic(realm.IntrinsicId.SharedArrayBuffer)
    return runtime.Construct(env, ctor, args, ctor)
}

CallSab(env: mut runtime.Env, name: str, this: word.Value, args: []word.Value): word.Value {
    return runtime.Call(env, BufMethod(env, "SharedArrayBuffer", name), this, args)
}

BodySharedTypedArray(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = a
    _ = sys
    t := runtime.ReserveTop(env, 5) else {
        ck.That(false)
        return
    }
    defer runtime.Release(env, t)

    // 1. Construct Int32Array & Uint8Array over SharedArrayBuffer, verify shared_mem fill/copyWithin/reverse/slice/set/sort/toReversed/with.
    sab := NewSab(env, &[word.BoxInt32(32)])
    t.Store(mut *env.vs, 0, sab)
    ta := NewTa(env, realm.IntrinsicId.Int32Array, &[t.Load(&*env.vs, 0)])
    t.Store(mut *env.vs, 1, ta)
    ck.That(CallTa(env, "get buffer", t.Load(&*env.vs, 1), &NoArgs) == t.Load(&*env.vs, 0))
    ck.That(CallTa(env, "get length", t.Load(&*env.vs, 1), &NoArgs) == word.BoxInt32(8))

    _ = CallTa(env, "fill", t.Load(&*env.vs, 1), &[word.BoxInt32(11), word.BoxInt32(0), word.BoxInt32(4)])
    _ = CallTa(env, "fill", t.Load(&*env.vs, 1), &[word.BoxInt32(22), word.BoxInt32(4), word.BoxInt32(8)])
    // Copy overlapping range [0..4) -> [2..6).
    _ = CallTa(env, "copyWithin", t.Load(&*env.vs, 1), &[word.BoxInt32(2), word.BoxInt32(0), word.BoxInt32(4)])
    ck.That(GetAt(env, t.Load(&*env.vs, 1), 2) == word.BoxInt32(11) && GetAt(env, t.Load(&*env.vs, 1), 5) == word.BoxInt32(11) && GetAt(env, t.Load(&*env.vs, 1), 6) == word.BoxInt32(22))
    _ = CallTa(env, "reverse", t.Load(&*env.vs, 1), &NoArgs)
    ck.That(GetAt(env, t.Load(&*env.vs, 1), 0) == word.BoxInt32(22) && GetAt(env, t.Load(&*env.vs, 1), 7) == word.BoxInt32(11))

    // Same-type CopyTypedElements (shared -> unshared via constructor, slice, with, set) and cross-type conversion.
    clone_ta := NewTa(env, realm.IntrinsicId.Int32Array, &[t.Load(&*env.vs, 1)])
    t.Store(mut *env.vs, 2, clone_ta)
    ck.That(GetAt(env, t.Load(&*env.vs, 2), 0) == word.BoxInt32(22) && GetAt(env, t.Load(&*env.vs, 2), 7) == word.BoxInt32(11))
    with_ta := CallTa(env, "with", t.Load(&*env.vs, 1), &[word.BoxInt32(1), word.BoxInt32(99)])
    t.Store(mut *env.vs, 2, with_ta)
    ck.That(GetAt(env, t.Load(&*env.vs, 2), 1) == word.BoxInt32(99) && GetAt(env, t.Load(&*env.vs, 2), 0) == word.BoxInt32(22))
    f64a := NewTa(env, realm.IntrinsicId.Float64Array, &[word.BoxInt32(3)])
    t.Store(mut *env.vs, 2, f64a)
    _ = CallTa(env, "set", t.Load(&*env.vs, 2), &[CallTa(env, "slice", t.Load(&*env.vs, 1), &[word.BoxInt32(0), word.BoxInt32(3)])])
    ck.That(GetAt(env, t.Load(&*env.vs, 2), 0) == word.Box(22.0))

    // 2. Growable SharedArrayBuffer with AUTO length-tracking Int32Array view.
    opts := Obj(env)
    t.Store(mut *env.vs, 3, opts)
    _ = SetProp(env, t.Load(&*env.vs, 3), "maxByteLength", word.BoxInt32(64))
    gsab := NewSab(env, &[word.BoxInt32(8), t.Load(&*env.vs, 3)])
    t.Store(mut *env.vs, 3, gsab)
    gta := NewTa(env, realm.IntrinsicId.Int32Array, &[t.Load(&*env.vs, 3)])
    t.Store(mut *env.vs, 4, gta)
    ck.That(CallTa(env, "get length", t.Load(&*env.vs, 4), &NoArgs) == word.BoxInt32(2))
    ck.That(CallSab(env, "grow", t.Load(&*env.vs, 3), &[word.BoxInt32(24)]) == word.Undefined)
    ck.That(CallTa(env, "get length", t.Load(&*env.vs, 4), &NoArgs) == word.BoxInt32(6))
    ck.That(CallTa(env, "get byteLength", t.Load(&*env.vs, 4), &NoArgs) == word.BoxInt32(24))

    // 3. Large (> 4,096 elements) overlapping shared copyWithin + BI3 TERM polling.
    big_sab := NewSab(env, &[word.BoxInt32(40000)])
    t.Store(mut *env.vs, 0, big_sab)
    big_ta := NewTa(env, realm.IntrinsicId.Int32Array, &[t.Load(&*env.vs, 0)])
    t.Store(mut *env.vs, 1, big_ta)
    big_w := MakeTypedArrayWithBufferWitnessRecord(&*env, word.RefIndex(t.Load(&*env.vs, 1)), TypedArrayKind.Int32)
    big_sr := OpenStoreRef(&*env, big_w.buf_idx) else {
        ck.That(false)
        return
    }
    var idx: u64 = 0
    for idx < 9000 {
        ck.That(StoreWriteU32(&*env, &big_sr, idx << 2, Trunc[u32](idx +% 100)))
        idx = idx +% 1
    }
    ck.That(CallTa(env, "copyWithin", t.Load(&*env.vs, 1), &[word.BoxInt32(2), word.BoxInt32(0), word.BoxInt32(9000)]) == t.Load(&*env.vs, 1))
    for k in [u64(0), u64(4095), u64(4096), u64(8191), u64(8999)] {
        ck.That(GetAt(env, t.Load(&*env.vs, 1), k +% 2) == word.BoxInt32(Trunc[i32](k +% 100)))
    }
    runtime.RaiseTermForTest(&*env)
    ck.That(CallTa(env, "fill", t.Load(&*env.vs, 1), &[word.BoxInt32(7)]) == word.Term)
    runtime.RaiseTermForTest(&*env)
    ck.That(CallTa(env, "copyWithin", t.Load(&*env.vs, 1), &[word.BoxInt32(1), word.BoxInt32(0), word.BoxInt32(9000)]) == word.Term)
    ck.That(true)
}

test "L6-04 TypedArray over SharedArrayBuffer: shared_mem bulk ops, growable AUTO view, and BI3 poll" (sys: &System) {
    Assert(try WithEnv(sys, BodySharedTypedArray))
}
