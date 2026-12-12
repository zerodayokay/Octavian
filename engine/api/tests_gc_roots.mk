// Why: Retained execution roots and peer realms must survive a moving collection.
// What: Heap verifier hooks, root scopes, peer realms, globals and publication.
// How: Inspect real relocated roots and check that planted shape faults are detected.

import oct_exec.runtime
import oct_heap.cage
import oct_heap.cx
import oct_heap.halo
import oct_heap.trusted
import oct_heap.word
import oct_object.bigint
import oct_object.elements
import std.atomic

CheckHookLive(w: &Inside, idx: u32, sid: u32): u32 {
    vctx := trusted.VerifyContext.New(w.env.s.c, &*w.env.s.bt, w.env.ss.Table())
    return CheckLiveWithShape(vctx.Ctx(), idx, sid)
}

CheckHookDead(w: &Inside, idx: u32, sid: u32): u32 {
    vctx := trusted.VerifyContext.New(w.env.s.c, &*w.env.s.bt, w.env.ss.Table())
    return CheckDeadWithShape(vctx.Ctx(), idx, sid)
}

ShapeAwareHooksBody(w: mut Inside, p: mut &Probe) {
    setup := "function makeAcc(x) { return function() { return x; }; } var sh_fn = makeAcc(42); var sh_arr = [1, 2, 3]; var sh_bi = BigInt('123456789012345678901234567890'); var sh_str = 'hello-' + 7; print(sh_fn(), sh_arr[1], typeof sh_bi, sh_str);"
    p.That(Prints(w, setup, "42 2 bigint hello-7\n"))
    CheckAfterCollect(mut w.env, false)
    p.That(!w.HeapLost())

    arr := PrototypeFixtureGlobal(w, "sh_arr")
    bi := PrototypeFixtureGlobal(w, "sh_bi")
    strv := PrototypeFixtureGlobal(w, "sh_str")
    if !word.IsObject(arr) || !word.IsBigInt(bi) || !word.IsString(strv) {
        p.That(false)
        return
    }
    arr_idx := word.RefIndex(arr)
    bi_idx := word.RefIndex(bi)
    str_idx := word.RefIndex(strv)
    arr_sid := w.env.s.bt.CellLoadShapeId(w.env.s.c, arr_idx, cage.CellHeaderBytes)
    str_sid := w.env.s.bt.CellLoadShapeId(w.env.s.c, str_idx, cage.CellHeaderBytes)
    p.That(CheckHookLive(&*w, arr_idx, arr_sid) == cx.CheckPassed)
    p.That(CheckHookLive(&*w, bi_idx, bigint.FormBigInt) == cx.CheckPassed)
    p.That(CheckHookLive(&*w, str_idx, str_sid) == cx.CheckPassed)

    // Plant an O4 kind corruption on `sh_arr` (`KindNone` while holding a store) and verify both hooks catch it.
    saved_aux := w.env.s.bt.CellLoadAux8(w.env.s.c, arr_idx, cage.ObjectHeaderBytes)
    p.That(w.env.s.bt.CellStoreAux8(w.env.s.c, arr_idx, cage.ObjectHeaderBytes, (saved_aux & (0xFF ^ cage.KindMask)) | elements.KindNone))
    p.That(CheckHookLive(&*w, arr_idx, arr_sid) == elements.VerifyFailO4)
    p.That(CheckHookDead(&*w, arr_idx, arr_sid) == elements.VerifyFailO4)
    CheckAfterCollect(mut w.env, false)
    p.That(w.HeapLost())
    w.env.s.agent_cx.flags = w.env.s.agent_cx.flags & ~cx.FlagIntegrity
    p.That(w.env.s.bt.CellStoreAux8(w.env.s.c, arr_idx, cage.ObjectHeaderBytes, saved_aux))
    CheckAfterCollect(mut w.env, false)
    p.That(!w.HeapLost())

    // Plant a BG1 BigInt normalization fault (zero top limb) and verify CheckLiveWithShape + CheckAfterCollect catch it.
    limbs := u64(w.env.s.bt.CellLoadRef32(w.env.s.c, bi_idx, bigint.HeaderBytes, bigint.OffLimbCount))
    bi_size := bigint.CellSize(limbs)
    top_off := bigint.OffLimbs +% ((limbs -% 1) << 3)
    saved_top := w.env.s.bt.CellLoadValue(w.env.s.c, bi_idx, bi_size, top_off)
    p.That(w.env.s.bt.CellStoreValue(w.env.s.c, bi_idx, bi_size, top_off, 0))
    p.That(CheckHookLive(&*w, bi_idx, bigint.FormBigInt) == bigint.VerifyFailBG1)
    CheckAfterCollect(mut w.env, false)
    p.That(w.HeapLost())
    w.env.s.agent_cx.flags = w.env.s.agent_cx.flags & ~cx.FlagIntegrity
    p.That(w.env.s.bt.CellStoreValue(w.env.s.c, bi_idx, bi_size, top_off, saved_top))
    CheckAfterCollect(mut w.env, false)
    p.That(!w.HeapLost())
}

test "HV1 shape-aware hooks: CheckLiveWithShape and CheckDeadWithShape report object, store, and BigInt faults cleanly" (sys: &System) {
    Assert(RunInsideWith(sys, GcOptions(0), ShapeAwareHooksBody))
}

NurseryAcceptanceBody(w: mut Inside, p: mut &Probe) {
    p.That(w.env.realm.IsSoleRealm())
    churn := "function churn(n) { var keep = 'live:' + (n - 1); var holder = { k: 7, s: '' }; var kept = []; var sum = 0; for (var i = 0; i < n; i++) { var o = { v: i, s: 'x' + i }; holder.s = o.s; sum = sum + (i % 10); if (i % 1000 === 0) kept.push(o); } return keep + ' ' + holder.k + ' ' + holder.s + ' ' + sum + ' ' + kept.length; } print(churn(20000));"
    p.That(Prints(w, churn, "live:19999 7 x19999 90000 20\n"))
    concat := "var cs = ''; for (var i = 0; i < 10000; i++) cs += 'x'; print(cs.length);"
    p.That(Prints(w, concat, "10000\n"))
    p.That(w.CollectionCount() > 0 && !w.HeapLost())
}

test "L-412 (7): attached nursery collects gc_churn and concat workloads cleanly under HV1 and sole-realm guard" (sys: &System) {
    Assert(RunInsideWith(sys, GcOptions(0), NurseryAcceptanceBody))
    Assert(RunInsideWith(sys, OptionsWith(halo.StressVerifyHeap | halo.StressEvacuateAll, 32), NurseryAcceptanceBody))
}

RootScopeRelocationBody(w: mut Inside, p: mut &Probe) {
    p.That(Prints(w, "var rs_obj = { answer: 42 }; var rs_str = 'root-' + 77;", ""))
    k_obj := Atom(mut w.env, "rs_obj") else {
        p.That(false)
        return
    }
    k_str := Atom(mut w.env, "rs_str") else {
        p.That(false)
        return
    }
    v_obj := w.env.realm.GetGlobalBinding(k_obj).val
    v_str := w.env.realm.GetGlobalBinding(k_str).val
    p.That(word.IsObject(v_obj) && word.IsString(v_str))
    old_obj := word.RefIndex(v_obj)
    old_str := word.RefIndex(v_str)
    p.That(halo.IndexInNursery(&*w.env.s.bt, old_obj) && halo.IndexInNursery(&*w.env.s.bt, old_str))

    rs := w.env.root_scope else {
        p.That(false)
        return
    }
    r_obj := rs.Push(v_obj)
    defer r_obj.Pop()
    r_str := rs.Push(v_str)
    defer r_str.Pop()

    // Drop JS globals so ONLY Env.root_scope keeps both young cells alive across moving GC.
    p.That(Prints(w, "rs_obj = null; rs_str = null; var s = ''; for (var i = 0; i < 12000; i++) s = 'x' + i;", ""))
    p.That(w.CollectionCount() > 0 && !w.HeapLost())

    moved_obj := r_obj.Get()
    moved_str := r_str.Get()
    p.That(word.IsObject(moved_obj) && word.IsString(moved_str))
    p.That(word.RefIndex(moved_obj) != old_obj && word.RefIndex(moved_str) != old_str)

    // Store relocated words back into globals and verify JS reads exact live contents + HV1 passes.
    var set_ok := true
    DefineGlobal(mut w.env, k_obj, moved_obj) else { set_ok = false }
    DefineGlobal(mut w.env, k_str, moved_str) else { set_ok = false }
    p.That(set_ok)
    p.That(Prints(w, "print(rs_obj.answer, rs_str);", "42 root-77\n"))
    p.That(!w.HeapLost())
}

test "O03 RootScope: Root[word.Value] handles on Env.root_scope survive and relocate across moving GC + HV1" (sys: &System) {
    Assert(RunInsideWith(sys, GcOptions(0), RootScopeRelocationBody))
}

ShadowRealmEngineBody(e: mut Engine, sc: &Scope, c: &Case into sc) {
    _ = sc
    var cl_opts := ClusterOptions.Default()
    cl_opts.proposals = ProposalShadowRealm
    var cl := e.NewCluster(c.a, cl_opts) else {
        c.probe.That(false)
        return
    }
    var p := c.probe
    census := cl.Enter(&*e, c.a, some(17), mut p, c.body) else {
        c.probe.That(false)
        cl.Close(e)
        return
    }
    // relaxed; read after octavian.Run returns
    c.probe.census_blocks.Store(census.leaked_blocks, atomic.Relaxed)
    cl.Close(e)
}

SecondaryRealmGcBody(w: mut Inside, p: mut &Probe) {
    script := "var sr = new ShadowRealm(); sr.evaluate(\"var peer_obj = { s: 'peer-' + 99, k: 42 };\"); var acc = ''; for (var i = 0; i < 4000; i++) acc = 'c' + i; $262.gc(); print(sr.evaluate(\"peer_obj.s + ':' + peer_obj.k\"), acc);"
    p.That(Prints(w, script, "peer-99:42 c3999\n"))
    p.That(!w.env.realm.IsSoleRealm() && w.env.realm.PeerCount() == 2)
    p.That(w.CollectionCount() > 0 && w.env.cycle.Markings() > 0 && !w.HeapLost())
}

test "O03 Secondary Realms: ShadowRealm peer roots survive moving nursery and full old-space evacuation + HV1" (sys: &System) {
    probe := Probe(seen: atomic.Atomic[u32].New(0), failed: atomic.Atomic[u32].New(0), census_blocks: atomic.Atomic[u64].New(99))
    c := Case(body: SecondaryRealmGcBody, probe: &probe, a: sys.arena)
    Run[&Case](sys.arena, sys.io, OptionsWith(halo.StressVerifyHeap | halo.StressEvacuateAll, 16), &c, ShadowRealmEngineBody) else {
        Assert(false)
        return
    }
    // relaxed; octavian.Run joined the body
    Assert(probe.AllHeld() && probe.census_blocks.Load(atomic.Relaxed) == 0)
}

EnvGlobalObjectRelocationBody(w: mut Inside, p: mut &Probe) {
    p.That(Prints(w, "var go_tmp = { tag: 88 };", ""))
    k_go := Atom(mut w.env, "go_tmp") else {
        p.That(false)
        return
    }
    go_val := w.env.realm.GetGlobalBinding(k_go).val
    p.That(word.IsObject(go_val))
    old_idx := word.RefIndex(go_val)
    p.That(halo.IndexInNursery(&*w.env.s.bt, old_idx))

    saved_go := w.env.global_object
    w.env.global_object = go_val
    p.That(Prints(w, "go_tmp = null; var s = ''; for (var i = 0; i < 12000; i++) s = 'g' + i;", ""))
    moved_go := w.env.global_object
    w.env.global_object = saved_go

    p.That(w.CollectionCount() > 0 && !w.HeapLost())
    p.That(word.IsObject(moved_go) && word.RefIndex(moved_go) != old_idx)
    var set_ok := true
    DefineGlobal(mut w.env, k_go, moved_go) else { set_ok = false }
    p.That(set_ok)
    p.That(Prints(w, "print(go_tmp.tag);", "88\n"))
    p.That(!w.HeapLost())
}

test "O03 Env.global_object: young nursery object stored in Env.global_object relocates in place across moving GC + HV1" (sys: &System) {
    Assert(RunInsideWith(sys, GcOptions(0), EnvGlobalObjectRelocationBody))
}

B5DirectCollectAndPublishBody(w: mut Inside, p: mut &Probe) {
    rs := w.env.root_scope else {
        p.That(false)
        return
    }

    // 1. Direct runtime.CollectNursery (used by tier_live.mk & first_helios_deopt_entry.mk) relocates both
    //    Env.root_scope handles and Env.global_object in place.
    p.That(Prints(w, "var b5_col_rs = { tag: 101 }; var b5_col_go = { tag: 202 };", ""))
    k_crs := Atom(mut w.env, "b5_col_rs") else {
        p.That(false)
        return
    }
    k_cgo := Atom(mut w.env, "b5_col_go") else {
        p.That(false)
        return
    }
    v_crs := w.env.realm.GetGlobalBinding(k_crs).val
    v_cgo := w.env.realm.GetGlobalBinding(k_cgo).val
    p.That(word.IsObject(v_crs) && word.IsObject(v_cgo))
    old_crs := word.RefIndex(v_crs)
    old_cgo := word.RefIndex(v_cgo)
    p.That(halo.IndexInNursery(&*w.env.s.bt, old_crs) && halo.IndexInNursery(&*w.env.s.bt, old_cgo))

    r_col := rs.Push(v_crs)
    defer r_col.Pop()
    p.That(Prints(w, "b5_col_rs = null; b5_col_go = null;", ""))
    saved_go1 := w.env.global_object
    w.env.global_object = v_cgo

    var col_ok := true
    {
        var sc1 := w.env.scratch.Sub() else {
            w.env.global_object = saved_go1
            p.That(false)
            return
        }
        defer sc1.Free()
        _ = runtime.CollectNursery(&sc1, mut w.env) else { col_ok = false }
    }
    moved_cgo := w.env.global_object
    w.env.global_object = saved_go1
    moved_crs := r_col.Get()
    p.That(col_ok && !w.HeapLost())
    p.That(word.IsObject(moved_crs) && word.RefIndex(moved_crs) != old_crs)
    p.That(word.IsObject(moved_cgo) && word.RefIndex(moved_cgo) != old_cgo)

    var restore1 := true
    DefineGlobal(mut w.env, k_crs, moved_crs) else { restore1 = false }
    DefineGlobal(mut w.env, k_cgo, moved_cgo) else { restore1 = false }
    p.That(restore1)
    p.That(Prints(w, "print(b5_col_rs.tag, b5_col_go.tag);", "101 202\n"))
    CheckAfterCollect(mut w.env, false)
    p.That(!w.HeapLost())

    // 2. Direct runtime.RunPublishStep3 (used by runtime/shared_struct.mk, agents/publish.mk, and
    //    builtins/atomics/shared_struct.mk) relocates Env.root_scope and Env.global_object across H7 nursery evacuation.
    p.That(Prints(w, "var b5_pub_rs = { tag: 303 }; var b5_pub_go = { tag: 404 }; var b5_pub_t = { tag: 505 };", ""))
    k_prs := Atom(mut w.env, "b5_pub_rs") else {
        p.That(false)
        return
    }
    k_pgo := Atom(mut w.env, "b5_pub_go") else {
        p.That(false)
        return
    }
    k_pt := Atom(mut w.env, "b5_pub_t") else {
        p.That(false)
        return
    }
    v_prs := w.env.realm.GetGlobalBinding(k_prs).val
    v_pgo := w.env.realm.GetGlobalBinding(k_pgo).val
    v_pt := w.env.realm.GetGlobalBinding(k_pt).val
    p.That(word.IsObject(v_prs) && word.IsObject(v_pgo) && word.IsObject(v_pt))
    old_prs := word.RefIndex(v_prs)
    old_pgo := word.RefIndex(v_pgo)
    old_pt := word.RefIndex(v_pt)
    p.That(halo.IndexInNursery(&*w.env.s.bt, old_prs) && halo.IndexInNursery(&*w.env.s.bt, old_pgo) && halo.IndexInNursery(&*w.env.s.bt, old_pt))

    r_pub := rs.Push(v_prs)
    defer r_pub.Pop()
    p.That(Prints(w, "b5_pub_rs = null; b5_pub_go = null;", ""))
    saved_go2 := w.env.global_object
    w.env.global_object = v_pgo

    var pub_ok := true
    {
        var sc2 := w.env.scratch.Sub() else {
            w.env.global_object = saved_go2
            p.That(false)
            return
        }
        defer sc2.Free()
        var ents := List[halo.PublishEntry].New(&sc2)
        defer { _ = ents.Done() }
        ents.Push(halo.PublishEntry(
            idx: old_pt,
            size_bytes: 32,
            is_string: false,
            is_slice: false,
            slice_parent: 0,
        )) else {
            w.env.global_object = saved_go2
            p.That(false)
            return
        }
        var no_refs: [0]halo.PublishRefSlot = []
        _ = runtime.RunPublishStep3(&sc2, mut w.env, mut ents, &no_refs) else { pub_ok = false }
    }
    moved_pgo := w.env.global_object
    w.env.global_object = saved_go2
    moved_prs := r_pub.Get()
    p.That(pub_ok && !w.HeapLost())
    p.That(word.IsObject(moved_prs) && word.RefIndex(moved_prs) != old_prs)
    p.That(word.IsObject(moved_pgo) && word.RefIndex(moved_pgo) != old_pgo)

    var restore2 := true
    DefineGlobal(mut w.env, k_prs, moved_prs) else { restore2 = false }
    DefineGlobal(mut w.env, k_pgo, moved_pgo) else { restore2 = false }
    p.That(restore2)
    p.That(Prints(w, "print(b5_pub_rs.tag, b5_pub_go.tag, b5_pub_t.tag);", "303 404 505\n"))
    CheckAfterCollect(mut w.env, false)
    p.That(!w.HeapLost())
}

test "O03 [B-5]: RunPublishStep3 and CollectNursery preserve and relocate Env.root_scope and Env.global_object + HV1" (sys: &System) {
    Assert(RunInsideWith(sys, GcOptions(0), B5DirectCollectAndPublishBody))
}
