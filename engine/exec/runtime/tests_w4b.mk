// Focused unit & soundness tests for Lane shape-keyed `ForInEnumCache` (`forin.mk`, `jobs_json_cache.mk`):
// 1. Repeated `ForInPrepareAt`/`ForInNextAt` on same fast shape hits `ForInEnumCache` (`fills == 1`, `hits >= 2`)
// 2. Empty fast object returns `word.Undefined` directly (0 allocations)
// 3. `Object.create(null)` fast object hits cache & enumerates keys cleanly
// 4. Mid-loop deletion (`DeleteOwnProperty`) causes `ForInNextAt` to detect shape change & skip deleted key
// 5. Prototype named mutation (`Object.prototype.extra = 1`) invalidates cached fast path & visits `"extra"`
// 6. Prototype indexed mutation (`Object.prototype[0] = "idx"`) invalidates cached fast path (`OffElements != 0`)
// 7. Own integer-index ordering (`{ b: 1, 0: "z", a: 2 }`) visits `"0", "b", "a"` in ES2025 order
// 8. Non-enumerable own properties are skipped cleanly

import oct_front.lumen
import oct_front.spectrum.ops
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.prop
import oct_object.realm
import oct_object.shape
import oct_object.string

W4bMakePrepareExited(st_reg: u32, obj_reg: u32): Exited {
    var ins := lumen.DecodedInstr(
        op: ops.Op.ForInPrepare,
        width: lumen.OperandWidth.Narrow,
        pc: 0,
        len: 4,
        operand_count: 2,
        operands: [lumen.OpReg(0); 5],
    )
    ins.operands[0] = lumen.OpReg(st_reg)
    ins.operands[1] = lumen.OpReg(obj_reg)
    return Exited(ins: PackExit(&ins), next: 4, k: NoAtom, strict: false)
}

W4bMakeNextExited(dst_reg: u32, st_reg: u32): Exited {
    var ins := lumen.DecodedInstr(
        op: ops.Op.ForInNext,
        width: lumen.OperandWidth.Narrow,
        pc: 4,
        len: 6,
        operand_count: 3,
        operands: [lumen.OpReg(0); 5],
    )
    ins.operands[0] = lumen.OpReg(dst_reg)
    ins.operands[1] = lumen.OpReg(st_reg)
    ins.operands[2] = lumen.OpJump(100)
    return Exited(ins: PackExit(&ins), next: 10, k: NoAtom, strict: false)
}

W4bCollectForInKeys(env: mut Env, fp: u64, obj_w: word.Value, a: &Arena): ?List[word.Value] {
    env.vs.WriteReg(fp, 0, obj_w)
    env.vs.WriteReg(fp, 1, word.Undefined)
    prep := W4bMakePrepareExited(1, 0)
    st := ForInPrepareAt(env, fp, &prep)
    if word.IsSentinel(st) {
        return none
    }
    env.vs.WriteReg(fp, 1, st)
    var out := List[word.Value].New(a)
    if word.IsUndefined(st) {
        return some(out)
    }
    nxt := W4bMakeNextExited(2, 1)
    for _ in 0..64 {
        res := ForInNextAt(env, fp, &nxt)
        if word.IsSentinel(res.raise) {
            return none
        }
        if res.pc != nxt.next {
            break
        }
        out.Push(env.vs.ReadReg(fp, 2)) else {
            return none
        }
    }
    return some(out)
}

W4bForInCacheBody(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    fp := PushTestFrame(env, 0) else {
        ck.That(false)
        return
    }
    defer {
        _ = PopFrame(mut *env.s.agent_cx, &*env.vs, fp)
    }

    ka := Atom(env, "a") else {
        ck.That(false)
        return
    }
    kb := Atom(env, "b") else {
        ck.That(false)
        return
    }
    kc := Atom(env, "c") else {
        ck.That(false)
        return
    }
    kh := Atom(env, "hidden") else {
        ck.That(false)
        return
    }
    kex := Atom(env, "extra") else {
        ck.That(false)
        return
    }

    // 1. Empty fast object: returns `word.Undefined` directly (0 state array allocation) and caches entry.
    empty_o := NewObj(env) else {
        ck.That(false)
        return
    }
    empty_w := word.EncodeObjectUnchecked(empty_o)
    empty_keys := W4bCollectForInKeys(env, fp, empty_w, fx.a) else {
        ck.That(false)
        return
    }
    ck.That(empty_keys.Len() == 0)
    ck.That(word.IsUndefined(env.vs.ReadReg(fp, 1)))
    ck.That(env.jobs.json_parse_cache.forin_cache.fills == 1)

    // 2. Fast object `{ a: 1, b: 2, hidden: 3 (non-enum), c: 4 }` -> caches once, hits on repeats, skips `hidden`.
    o1 := NewObj(env) else {
        ck.That(false)
        return
    }
    o1_w := word.EncodeObjectUnchecked(o1)
    ck.That(GenericSetNamed(env, o1_w, ka, word.BoxInt32(1), false) == word.BoxInt32(1))
    ck.That(GenericSetNamed(env, o1_w, kb, word.BoxInt32(2), false) == word.BoxInt32(2))
    kh_key := prop.AtomPropertyKey(env.s.Cells(), kh)
    ck.That(DefineOwnProperty(env, o1, kh_key, &DataDescriptor(word.BoxInt32(3), shape.AttrWritable | shape.AttrConfigurable)) == word.True)
    ck.That(GenericSetNamed(env, o1_w, kc, word.BoxInt32(4), false) == word.BoxInt32(4))

    fills_before := env.jobs.json_parse_cache.forin_cache.fills
    hits_before := env.jobs.json_parse_cache.forin_cache.hits
    k1 := W4bCollectForInKeys(env, fp, o1_w, fx.a) else {
        ck.That(false)
        return
    }
    ck.That(k1.Len() == 3 && IsStr(env, k1[0], "a") && IsStr(env, k1[1], "b") && IsStr(env, k1[2], "c"))
    ck.That(env.jobs.json_parse_cache.forin_cache.fills == fills_before +% 1)

    // Two repeats MUST hit `ForInEnumCache` with zero extra fills!
    for _ in 0..2 {
        kr := W4bCollectForInKeys(env, fp, o1_w, fx.a) else {
            ck.That(false)
            return
        }
        ck.That(kr.Len() == 3 && IsStr(env, kr[0], "a") && IsStr(env, kr[1], "b") && IsStr(env, kr[2], "c"))
    }
    ck.That(env.jobs.json_parse_cache.forin_cache.fills == fills_before +% 1)
    ck.That(env.jobs.json_parse_cache.forin_cache.hits == hits_before +% 2)

    // 3. `Object.create(null)` fast object hits cache & enumerates keys cleanly.
    null_root := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceOrdinary, realm.ProtoNull, 4, 0, env.realm.Subspace(), 0)) else {
        ck.That(false)
        return
    }
    null_rec := env.ss.GetShape(null_root)
    var h0 := HeapOf(mut *env.s)
    null_o := closure.NewObjectCell(mut h0, null_root, &null_rec, elements.KindPackedInt32, &closure.NoSlots) else {
        ck.That(false)
        return
    }
    null_w := word.EncodeObjectUnchecked(null_o.idx)
    ck.That(GenericSetNamed(env, null_w, ka, word.BoxInt32(10), false) == word.BoxInt32(10))
    ck.That(GenericSetNamed(env, null_w, kb, word.BoxInt32(20), false) == word.BoxInt32(20))
    kn1 := W4bCollectForInKeys(env, fp, null_w, fx.a) else {
        ck.That(false)
        return
    }
    ck.That(kn1.Len() == 2 && IsStr(env, kn1[0], "a") && IsStr(env, kn1[1], "b"))
    hits_null := env.jobs.json_parse_cache.forin_cache.hits
    kn2 := W4bCollectForInKeys(env, fp, null_w, fx.a) else {
        ck.That(false)
        return
    }
    ck.That(kn2.Len() == 2 && env.jobs.json_parse_cache.forin_cache.hits == hits_null +% 1)

    // 4. Mid-loop deletion: deleting `"b"` after visiting `"a"` MUST skip `"b"` and visit `"c"`.
    env.vs.WriteReg(fp, 0, o1_w)
    prep := W4bMakePrepareExited(1, 0)
    st_del := ForInPrepareAt(env, fp, &prep)
    ck.That(word.IsObject(st_del))
    env.vs.WriteReg(fp, 1, st_del)
    nxt := W4bMakeNextExited(2, 1)
    r_a := ForInNextAt(env, fp, &nxt)
    ck.That(r_a.pc == nxt.next && IsStr(env, env.vs.ReadReg(fp, 2), "a"))
    // Delete `"b"` mid-loop (mutates `o1`'s shape -> `ForInTryFastNext` detects shape mismatch & checks `GenericHasKeyed`).
    sb := Str(env, "b") else {
        ck.That(false)
        return
    }
    ck.That(GenericDeleteKeyed(env, o1_w, sb, false) == word.True)
    r_c := ForInNextAt(env, fp, &nxt)
    ck.That(r_c.pc == nxt.next && IsStr(env, env.vs.ReadReg(fp, 2), "c"))
    r_end := ForInNextAt(env, fp, &nxt)
    ck.That(r_end.pc != nxt.next)

    // 5. Own integer-index ordering (`{ b: 1, 0: "z", a: 2 }`): must bypass fast cache and visit `"0", "b", "a"`.
    idx_o := NewObj(env) else {
        ck.That(false)
        return
    }
    idx_w := word.EncodeObjectUnchecked(idx_o)
    ck.That(GenericSetNamed(env, idx_w, kb, word.BoxInt32(1), false) == word.BoxInt32(1))
    ck.That(GenericSetKeyed(env, idx_w, word.BoxInt32(0), word.BoxInt32(99), false) == word.BoxInt32(99))
    ck.That(GenericSetNamed(env, idx_w, ka, word.BoxInt32(2), false) == word.BoxInt32(2))
    k_idx := W4bCollectForInKeys(env, fp, idx_w, fx.a) else {
        ck.That(false)
        return
    }
    ck.That(k_idx.Len() == 3 && IsStr(env, k_idx[0], "0") && IsStr(env, k_idx[1], "b") && IsStr(env, k_idx[2], "a"))

    // 6. Prototype INDEXED mutation (`Object.prototype[0] = 77`): `OffElements != 0` invalidates cached fast path!
    o2 := NewObj(env) else {
        ck.That(false)
        return
    }
    o2_w := word.EncodeObjectUnchecked(o2)
    ck.That(GenericSetNamed(env, o2_w, ka, word.BoxInt32(1), false) == word.BoxInt32(1))
    k_pre := W4bCollectForInKeys(env, fp, o2_w, fx.a) else {
        ck.That(false)
        return
    }
    ck.That(k_pre.Len() == 1 && IsStr(env, k_pre[0], "a"))

    obj_proto_w := env.realm.GetIntrinsic(realm.IntrinsicId.ObjectProto)
    ck.That(GenericSetKeyed(env, obj_proto_w, word.BoxInt32(0), word.BoxInt32(77), false) == word.BoxInt32(77))
    k_pidx := W4bCollectForInKeys(env, fp, o2_w, fx.a) else {
        ck.That(false)
        return
    }
    ck.That(k_pidx.Len() == 2 && IsStr(env, k_pidx[0], "a") && IsStr(env, k_pidx[1], "0"))

    // 7. Prototype NAMED mutation (`Object.prototype.extra = 88`): shape change invalidates cached fast path!
    ck.That(GenericSetNamed(env, obj_proto_w, kex, word.BoxInt32(88), false) == word.BoxInt32(88))
    k_pnamed := W4bCollectForInKeys(env, fp, o2_w, fx.a) else {
        ck.That(false)
        return
    }
    ck.That(k_pnamed.Len() == 3 && IsStr(env, k_pnamed[0], "a") && IsStr(env, k_pnamed[1], "0") && IsStr(env, k_pnamed[2], "extra"))
}

test "W4B: shape-keyed ForInEnumCache hits, empty zero-alloc, null proto, mid-loop delete, index order, and proto mutations" (sys: &System) {
    Assert(WithEnv(sys, W4bForInCacheBody).Must())
}
