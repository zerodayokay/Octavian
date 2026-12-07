import builtins.array
import oct_heap.barrier
import oct_heap.halo
import oct_heap.word
import oct_object.elements
import oct_object.string
import runtime

/// Appends decimal unsigned integer `v` into `dst`.
W3cPushU32(dst: mut List[u8], v: u32) {
    if v == 0 {
        dst.Push(0x30) else {}
        return
    }
    var tmp: [10]u8 = [0; 10]
    var n := 0
    var x := v
    for x > 0 {
        q := x / 10
        tmp[n] = 0x30 + Trunc[u8](x -% q *% 10)
        x = q
        n += 1
    }
    var i := n - 1
    for i >= 0 {
        dst.Push(tmp[i]) else {}
        i -= 1
    }
}

/// Appends `s` to `dst`, returning false on OOM.
W3cAppendStr(dst: mut List[u8], s: str): bool {
    dst.Extend(s.AsBytes()) else {
        return false
    }
    return true
}

/// Appends byte `b` to `dst`, returning false on OOM.
W3cPushByte(dst: mut List[u8], b: u8): bool {
    dst.Push(b) else {
        return false
    }
    return true
}

/// Verifies `MaterializeChunkedArray` bulk write + per-card-line write-barrier soundness for `N = 3000`
/// large-space `KindPackedRef32` and `KindPackedAny` arrays across a moving nursery collection .
LargeChunkedArrayGcBody(env: mut runtime.Env, ck: mut string.Checks) {
    // Attach nursery so freshly parsed child objects land in the nursery while the 3000-element store (> 8 KiB)
    // lands in LargeAllocator, exercising old/large -> nursery remembered-set & card-line barriers!
    env.s.nursery.Attach(env.s.c, mut *env.s.agent_cx)

    // 1. Build N = 3000 JSON object array (`KindPackedRef32`, store size = 24 + 3000*4 = 12,024 > MediumMaxBytes).
    var sc := env.scratch.Sub() else {
        ck.That(false)
        return
    }
    defer sc.Free()
    var json_objs := List[u8].New(&sc)
    if !W3cPushByte(mut json_objs, 0x5B) {
        ck.That(false)
        return
    }
    var i: u32 = 0
    for i < 3000 {
        if i > 0 && !W3cPushByte(mut json_objs, 0x2C) {
            ck.That(false)
            return
        }
        if !W3cAppendStr(mut json_objs, "{\"id\":") {
            ck.That(false)
            return
        }
        W3cPushU32(mut json_objs, i)
        if !W3cAppendStr(mut json_objs, ",\"tag\":\"v") {
            ck.That(false)
            return
        }
        W3cPushU32(mut json_objs, i)
        if !W3cAppendStr(mut json_objs, "\"}") {
            ck.That(false)
            return
        }
        i = i +% 1
    }
    if !W3cPushByte(mut json_objs, 0x5D) {
        ck.That(false)
        return
    }
    in_s := env.s.NewFlatTrustedAscii(json_objs.Items()) else {
        ck.That(false)
        return
    }
    arr_val := CallJ(env, "parse", [word.EncodeStringUnchecked(in_s)][..])
    if !array.IsArray(env, arr_val) {
        ck.That(false)
        return
    }
    arr_idx := word.RefIndex(arr_val)
    var h0 := runtime.HeapOf(mut *env.s)
    sv0 := elements.ReadStore(&h0, arr_idx)
    ck.That(sv0.len == 3000 && sv0.kind == elements.KindPackedRef32 && !halo.IndexInNursery(h0.Blocks(), sv0.idx))
    ck.That(env.s.bctx.RememberedLen() > 0)

    // Root `arr_val` in `env.global_object` and run a moving nursery collection so all 3,000 child objects relocate!
    env.global_object = arr_val
    stats := runtime.CollectNursery(&sc, env) else {
        ck.That(false)
        return
    }
    ck.That(stats.copied >= 3000)

    // Round-trip `JSON.stringify` after nursery relocation: every one of the 3,000 objects must survive intact!
    out_val := CallJ(env, "stringify", [env.global_object][..])
    ck.That(IsText(env, out_val, json_objs.Items()))

    // 2. Build N = 3000 mixed JSON array (`KindPackedAny`, store size = 24 + 3000*8 = 24,024 > MediumMaxBytes).
    var json_mix := List[u8].New(&sc)
    if !W3cPushByte(mut json_mix, 0x5B) {
        ck.That(false)
        return
    }
    i = 0
    for i < 3000 {
        if i > 0 && !W3cPushByte(mut json_mix, 0x2C) {
            ck.That(false)
            return
        }
        rem := i % 4
        if rem == 0 {
            W3cPushU32(mut json_mix, i)
        } else if rem == 1 {
            if !W3cAppendStr(mut json_mix, "{\"k\":") {
                ck.That(false)
                return
            }
            W3cPushU32(mut json_mix, i)
            if !W3cPushByte(mut json_mix, 0x7D) {
                ck.That(false)
                return
            }
        } else if rem == 2 {
            if !W3cAppendStr(mut json_mix, "\"s") {
                ck.That(false)
                return
            }
            W3cPushU32(mut json_mix, i)
            if !W3cPushByte(mut json_mix, 0x22) {
                ck.That(false)
                return
            }
        } else {
            if !W3cAppendStr(mut json_mix, "true") {
                ck.That(false)
                return
            }
        }
        i = i +% 1
    }
    if !W3cPushByte(mut json_mix, 0x5D) {
        ck.That(false)
        return
    }
    mix_s := env.s.NewFlatTrustedAscii(json_mix.Items()) else {
        ck.That(false)
        return
    }
    mix_val := CallJ(env, "parse", [word.EncodeStringUnchecked(mix_s)][..])
    if !array.IsArray(env, mix_val) {
        ck.That(false)
        return
    }
    mix_idx := word.RefIndex(mix_val)
    var h1 := runtime.HeapOf(mut *env.s)
    sv1 := elements.ReadStore(&h1, mix_idx)
    ck.That(sv1.len == 3000 && sv1.kind == elements.KindPackedAny && !halo.IndexInNursery(h1.Blocks(), sv1.idx))
    env.global_object = mix_val
    stats2 := runtime.CollectNursery(&sc, env) else {
        ck.That(false)
        return
    }
    ck.That(stats2.copied >= 1500)
    mix_out := CallJ(env, "stringify", [env.global_object][..])
    ck.That(IsText(env, mix_out, json_mix.Items()))

    // 3. Also verify under StressBarrierSlow fallback path.
    env.s.agent_cx.stress = env.s.agent_cx.stress | barrier.StressBarrierSlow
    slow_in := env.s.NewFlatTrustedAscii(json_objs.Items()) else {
        ck.That(false)
        return
    }
    slow_val := CallJ(env, "parse", [word.EncodeStringUnchecked(slow_in)][..])
    env.global_object = slow_val
    _ = runtime.CollectNursery(&sc, env) else {
        ck.That(false)
        return
    }
    ck.That(IsText(env, CallJ(env, "stringify", [env.global_object][..]), json_objs.Items()))
    env.s.agent_cx.stress = env.s.agent_cx.stress & (0xFFFF_FFFF ^ barrier.StressBarrierSlow)
    env.global_object = word.Undefined
}

test "W3C JSON.parse N=3000 large chunked arrays (Ref32, Any, StressBarrierSlow) survive moving nursery GC" (sys: &System) {
    Assert(try WithEnv(sys, LargeChunkedArrayGcBody))
}

/// Verifies `ParseText` stack input buffer boundaries (2, 1023, 1024, 1025) and large pinned flat strings (> 8 KiB).
ParseTextBoundaryBody(env: mut runtime.Env, ck: mut string.Checks) {
    var sc := env.scratch.Sub() else {
        ck.That(false)
        return
    }
    defer sc.Free()

    // Test exact lengths around the 1024-byte stack buffer boundary and > 8 KiB large flat string.
    targets: [5]int = [2, 1023, 1024, 1025, 16384]
    for target in targets {
        var buf := List[u8].New(&sc)
        if !W3cPushByte(mut buf, 0x22) {
            ck.That(false)
            return
        }
        for k in 0..(target - 2) {
            if !W3cPushByte(mut buf, 0x61 + Trunc[u8](Cast[u64](k % 26))) {
                ck.That(false)
                return
            }
        }
        if !W3cPushByte(mut buf, 0x22) {
            ck.That(false)
            return
        }
        ck.That(buf.Len() == target)
        s := env.s.NewFlatTrustedAscii(buf.Items()) else {
            ck.That(false)
            return
        }
        v := CallJ(env, "parse", [word.EncodeStringUnchecked(s)][..])
        ck.That(IsText(env, v, buf.Items()[1..target - 1]))
    }
}

test "W3C JSON.parse ParseText stack buffer boundaries (2..1025) and large pinned flat strings" (sys: &System) {
    Assert(try WithEnv(sys, ParseTextBoundaryBody))
}
