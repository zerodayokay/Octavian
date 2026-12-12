// Why: replacing literal delimiters should not allocate a JS substring for every field.
// What: tests for replaceAll allocation, non-overlap, surrogate joins and template dispatch.
// How: call the builtin on flat strings in a fresh nursery and measure its bump cursor.

import oct_object.realm
import oct_object.string
import runtime

LiteralAllocationBody(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
    _ = a
    fn_obj := NativeObject(env, NStrReplaceAll, false) else {
        ck.That(false)
        return
    }
    input := Str(env, "a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p")
    args := [Str(env, ","), Str(env, "|")]
    want := "a|b|c|d|e|f|g|h|i|j|k|l|m|n|o|p"
    before := env.s.agent_cx.alloc_top
    result := runtime.Call(env, fn_obj, input, &args)
    used := u64(env.s.agent_cx.alloc_top -% before)
    ck.That(StrIs(env, result, want))
    ck.That(used == string.FlatCellSize(Cast[u64](want.AsBytes().Len())))
}

test "literal replaceAll allocates only its final flat string on the JS heap" (sys: &System) {
    Assert(WithEnv(sys, LiteralAllocationBody).Must())
}

LiteralEdgesBody(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
    _ = a
    ck.That(StrIs(env, CallNative(env, NStrReplaceAll, Str(env, "aaaaa"), &[Str(env, "aa"), Str(env, "X")]), "XXa"))
    ck.That(StrIs(env, CallNative(env, NStrReplaceAll, Str(env, "abc"), &[Str(env, ""), Str(env, "!")]), "!a!b!c!"))
    ck.That(StrIs(env, CallNative(env, NStrReplaceAll, Str(env, "🚲雨🚲雨"), &[Str(env, "🚲"), Str(env, "晴")]), "晴雨晴雨"))
    ck.That(StrIs(env, CallNative(env, NStrReplaceAll, Str(env, "a-a"), &[Str(env, "a"), Str(env, "$&$$")]), "a$-a$"))
    // Removing the intervening character joins two lone surrogates into U+1F600.
    seam: [7]u8 = [0xED, 0xA0, 0xBD, b'!', 0xED, 0xB8, 0x80]
    ck.That(StrIs(env, CallNative(env, NStrReplaceAll, BytesStr(env, &seam), &[Str(env, "!"), Str(env, "")]), "😀"))
    low: [3]u8 = [0xED, 0xB8, 0x80]
    ck.That(StrIs(env, CallNative(env, NStrReplaceAll, BytesStr(env, seam[0..4]), &[Str(env, "!"), BytesStr(env, &low)]), "😀"))
    ck.That(BytesStrIs(env, CallNative(env, NStrReplaceAll, Str(env, "😀"), &[BytesStr(env, &low), Str(env, "!")]), seam[0..4]))
    ck.That(StrIs(env, CallNative(env, NStrReplaceAll, Str(env, ""), &[Str(env, ""), Str(env, "")]), ""))
    ck.That(StrIs(env, CallNative(env, NStrReplaceAll, Str(env, ""), &[Str(env, ""), Str(env, "abc")]), "abc"))
    ck.That(StrIs(env, CallNative(env, NStrReplaceAll, Str(env, "hello"), &[Str(env, "z"), Str(env, "abc")]), "hello"))
    ck.That(StrIs(env, CallNative(env, NStrReplaceAll, Str(env, "a,b,c"), &[Str(env, ","), Str(env, " | ")]), "a | b | c"))
}

test "literal replaceAll respects UTF-16, non-overlap and dollar substitutions" (sys: &System) {
    Assert(WithEnv(sys, LiteralEdgesBody).Must())
}

LiteralRangeBody(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
    // With 2^15 one-unit matches and a replacement of length 2^15, the result
    // would exceed StringMaxUnits. Only the input needs storage.
    side: int = 1 << 15
    src := a.Slice[u8](side) else {
        ck.That(false)
        return
    }
    for i in 0..side {
        src[i] = b'a'
    }
    s := BytesStr(env, src[..])
    result := CallNative(env, NStrReplaceAll, s, &[Str(env, "a"), s])
    ck.That(ThrewOf(env, result, realm.IntrinsicId.RangeErrorProto))
}

test "literal replaceAll rejects oversized output before reserving its buffer" (sys: &System) {
    Assert(WithEnv(sys, LiteralRangeBody).Must())
}
