// Focused unit tests for Lane `JSON.parse` LIFO scratch-frame reuse (`JsonInputFrameMaxBytes`),
// re-entrant `reviver` calling `JSON.parse`, and oversized (`> 524 KiB`) fallback.

import oct_heap.word
import oct_object.string
import runtime

/// Appends decimal unsigned integer `v` into `dst`.
W4bJsonPushU32(dst: mut List[u8], v: u32) {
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

/// Builds a valid flat ASCII JSON object array `[{"k":0,"v":"val0"}, ...]` of `count` entries.
W4bBuildJsonPayload(sc: &Arena, count: u32): ?List[u8] {
    var buf := List[u8].New(sc)
    buf.Push(0x5B) else { return none }
    var i: u32 = 0
    for i < count {
        if i > 0 {
            buf.Push(0x2C) else { return none }
        }
        buf.Extend("{\"k\":".AsBytes()) else { return none }
        W4bJsonPushU32(mut buf, i)
        buf.Extend(",\"v\":\"val".AsBytes()) else { return none }
        W4bJsonPushU32(mut buf, i)
        buf.Extend("\"}".AsBytes()) else { return none }
        i = i +% 1
    }
    buf.Push(0x5D) else { return none }
    return some(buf)
}

W4bJsonReuseBody(env: mut runtime.Env, ck: mut string.Checks) {
    // 1. Repeated parses of a ~20 KiB payload (`> 1024 && <= JsonInputFrameMaxBytes`) hit the LIFO frame path,
    // populate `pools_reserved`, keep `active_parses == 0` after each parse, and round-trip identically.
    var sc := env.scratch.Sub() else {
        ck.That(false)
        return
    }
    defer sc.Free()
    buf20k := W4bBuildJsonPayload(&sc, 900) else {
        ck.That(false)
        return
    }
    ck.That(buf20k.Len() > 16384 && buf20k.Len() <= runtime.JsonInputFrameMaxBytes)
    s20k := env.s.NewFlatTrustedAscii(buf20k.Items()) else {
        ck.That(false)
        return
    }
    s20k_w := word.EncodeStringUnchecked(s20k)
    for rep in 0..10 {
        parsed := CallJ(env, "parse", [s20k_w][..])
        ck.That(parsed != word.Exc && word.IsObject(parsed))
        if rep == 0 || rep == 9 {
            ck.That(IsText(env, CallJ(env, "stringify", [parsed][..]), buf20k.Items()))
        }
    }
    ck.That(env.jobs.json_parse_cache.pools_reserved)
    ck.That(env.jobs.json_parse_cache.active_parses == 0)

    // 2. Oversized payload (`> JsonInputFrameMaxBytes`, ~540 KiB) falls back cleanly to `env.scratch.Sub`.
    buf_big := W4bBuildJsonPayload(&sc, 22000) else {
        ck.That(false)
        return
    }
    ck.That(buf_big.Len() > runtime.JsonInputFrameMaxBytes)
    s_big := env.s.NewFlatTrustedAscii(buf_big.Items()) else {
        ck.That(false)
        return
    }
    parsed_big := CallJ(env, "parse", [word.EncodeStringUnchecked(s_big)][..])
    ck.That(parsed_big != word.Exc && word.IsObject(parsed_big))
    ck.That(env.jobs.json_parse_cache.active_parses == 0)
    ck.That(IsText(env, CallJ(env, "stringify", [parsed_big][..]), buf_big.Items()))
}

W4bJsonReentrantBody(env: mut runtime.Env, ck: mut string.Checks) {
    // Verify standard reviver (`CbDrop`) AND active re-entrancy (`active_parses == 1`) on >1 KiB input:
    // re-entrant `JSON.parse` inside a reviver bypasses the LIFO scratch frame (`env.scratch.Sub` fallback)
    // and leaves `active_parses` cleanly restored.
    var sc := env.scratch.Sub() else {
        ck.That(false)
        return
    }
    defer sc.Free()
    outer_buf := W4bBuildJsonPayload(&sc, 60) else {
        ck.That(false)
        return
    }
    ck.That(outer_buf.Len() > 1024 && outer_buf.Len() <= runtime.JsonInputFrameMaxBytes)
    outer_s := env.s.NewFlatTrustedAscii(outer_buf.Items()) else {
        ck.That(false)
        return
    }
    rev_cb := Callback(env, 1)
    v1 := CallJ(env, "parse", [word.EncodeStringUnchecked(outer_s), rev_cb][..])
    ck.That(v1 != word.Exc && word.IsObject(v1))
    ck.That(env.jobs.json_parse_cache.active_parses == 0)

    // Simulate active outer `JSON.parse` re-entering `JSON.parse` from a reviver.
    env.jobs.json_parse_cache.active_parses = 1
    v2 := CallJ(env, "parse", [word.EncodeStringUnchecked(outer_s)][..])
    ck.That(v2 != word.Exc && word.IsObject(v2))
    ck.That(env.jobs.json_parse_cache.active_parses == 1)
    ck.That(IsText(env, CallJ(env, "stringify", [v2][..]), outer_buf.Items()))
    env.jobs.json_parse_cache.active_parses = 0
}

test "W4B JSON.parse reuses LIFO scratch frame for >1 KiB payloads and falls back cleanly above 524 KiB" (sys: &System) {
    Assert(try WithEnv(sys, W4bJsonReuseBody))
}

test "W4B JSON.parse handles reviver on >1 KiB payloads with active_parses balanced" (sys: &System) {
    Assert(try WithEnv(sys, W4bJsonReentrantBody))
}
