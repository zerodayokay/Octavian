import builtins.buffer
import oct_heap.word
import oct_object.realm
import oct_object.string
import oct_object.value
import runtime

// W1D B2 regression tests: explicit-length TypedArray construction and subarray over >1 GiB Wasm ArrayBuffers.

BodyLargeWasmTypedArray(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = a
    _ = sys
    t := runtime.ReserveTop(env, 4) else {
        ck.That(false)
        return
    }
    defer runtime.Release(env, t)

    // 2 GiB (0x8000_0000) page-scaled external Wasm ArrayBuffer.
    two_gib: u64 = 0x8000_0000
    big := buffer.NewExternalWasmArrayBuffer(env, 9, two_gib, two_gib)
    ck.That(buffer.IsArrayBufferObj(&*env, big))
    t.Store(mut *env.vs, 0, big)

    // Explicit-length Uint8Array(big, 0, 0x8000_0000) must succeed with exact length and byteLength.
    u8_len := value.FromNumber(Cast[f64](two_gib))
    u8a := NewTa(env, realm.IntrinsicId.Uint8Array, [t.Load(&*env.vs, 0), word.BoxInt32(0), u8_len][..])
    ck.That(TypedArrayKindOf(&*env, u8a).IsSome())
    t.Store(mut *env.vs, 1, u8a)
    ck.That(CallTa(env, "get length", t.Load(&*env.vs, 1), NoArgs[..]) == u8_len)
    ck.That(CallTa(env, "get byteLength", t.Load(&*env.vs, 1), NoArgs[..]) == u8_len)

    // Explicit-length Int32Array(big, 0, 0x2000_0000) must succeed with exact length and byteLength.
    i32_len_u64: u64 = 0x2000_0000
    i32_len := value.FromNumber(Cast[f64](i32_len_u64))
    i32a := NewTa(env, realm.IntrinsicId.Int32Array, [t.Load(&*env.vs, 0), word.BoxInt32(0), i32_len][..])
    ck.That(TypedArrayKindOf(&*env, i32a).IsSome())
    t.Store(mut *env.vs, 2, i32a)
    ck.That(CallTa(env, "get length", t.Load(&*env.vs, 2), NoArgs[..]) == i32_len)
    ck.That(CallTa(env, "get byteLength", t.Load(&*env.vs, 2), NoArgs[..]) == u8_len)

    // subarray(0, 0x8000_0000) over the 2 GiB Uint8Array must succeed.
    sub := CallTa(env, "subarray", t.Load(&*env.vs, 1), [word.BoxInt32(0), u8_len][..])
    ck.That(TypedArrayKindOf(&*env, sub).IsSome())
    t.Store(mut *env.vs, 3, sub)
    ck.That(CallTa(env, "get length", t.Load(&*env.vs, 3), NoArgs[..]) == u8_len)
    ck.That(CallTa(env, "get byteLength", t.Load(&*env.vs, 3), NoArgs[..]) == u8_len)

    // 1 past end or offset+len past end must throw RangeError cleanly (no overflow wrap).
    ck.That(ThrewRange(env, NewTa(env, realm.IntrinsicId.Uint8Array, [t.Load(&*env.vs, 0), word.BoxInt32(0), value.FromNumber(Cast[f64](two_gib +% 1))][..])))
    ck.That(ThrewRange(env, NewTa(env, realm.IntrinsicId.Int32Array, [t.Load(&*env.vs, 0), word.BoxInt32(0), value.FromNumber(Cast[f64](i32_len_u64 +% 1))][..])))
    ck.That(ThrewRange(env, NewTa(env, realm.IntrinsicId.Uint8Array, [t.Load(&*env.vs, 0), word.BoxInt32(4), u8_len][..])))
}

test "W1D B2 explicit-length TypedArray and subarray over 2 GiB Wasm ArrayBuffer" (sys: &System) {
    Assert(try WithEnv(sys, BodyLargeWasmTypedArray))
}
