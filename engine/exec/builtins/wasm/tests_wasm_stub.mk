import builtins.errors
import builtins.object
import oct_heap.word
import oct_object.realm
import oct_object.string
import runtime

// W1D tests for WebAssembly error constructors (CompileError, LinkError, RuntimeError) and stub wiring.

const WasmStubNatives: [5]runtime.NativeFn = [
    WebAssemblyCompileErrorConstructor,
    WebAssemblyLinkErrorConstructor,
    WebAssemblyRuntimeErrorConstructor,
    WebAssemblyValidate,
    errors.IsErrorNative,
]

OwnHiddenProp(env: mut runtime.Env, o: word.Value, name: str): word.Value {
    key := object.NamedKey(env, name) else {
        return word.Exc
    }
    d := (runtime.GetOwnProperty(env, word.RefIndex(o), key) else { none }) else {
        return word.Exc
    }
    return if runtime.IsDataDescriptor(&d) && d.attrs == errors.HiddenAttrs { d.value } else { word.Exc }
}

PutProp(env: mut runtime.Env, o: word.Value, name: str, v: word.Value): bool {
    atom := object.Atom(env, name) else {
        return false
    }
    return !word.IsSentinel(runtime.GenericDefineNamed(env, o, atom, v))
}

WasmErrorCtorsBody(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
    _ = a
    ck.That(Layer() >= 4)
    // Wire the three WebAssembly error prototypes onto the test realm.
    for proto_id in [
        realm.IntrinsicId.WebAssemblyCompileErrorProto,
        realm.IntrinsicId.WebAssemblyLinkErrorProto,
        realm.IntrinsicId.WebAssemblyRuntimeErrorProto,
    ] {
        p := object.NewObj(env) else {
            ck.That(false)
            return
        }
        ck.That(env.realm.SetIntrinsic(proto_id, p))
    }

    msg := object.Str(env, "bad wasm") else {
        ck.That(false)
        return
    }
    opts := object.NewObj(env) else {
        ck.That(false)
        return
    }
    ck.That(PutProp(env, opts, "cause", word.BoxInt32(99)))

    // Call without `new` and verify prototype, hidden message, cause, and Error.isError.
    ce := object.CallNative(env, 0, word.Undefined, [msg, opts][..])
    ck.That(word.IsObject(ce) && runtime.GetPrototypeOf(env, word.RefIndex(ce)) == env.realm.GetIntrinsic(realm.IntrinsicId.WebAssemblyCompileErrorProto))
    ck.That(object.IsStr(env, OwnHiddenProp(env, ce, "message"), "bad wasm") && OwnHiddenProp(env, ce, "cause") == word.BoxInt32(99))
    ck.That(object.CallNative(env, 4, word.Undefined, [ce][..]) == word.True)

    le := object.CallNative(env, 1, word.Undefined, [msg][..])
    ck.That(word.IsObject(le) && runtime.GetPrototypeOf(env, word.RefIndex(le)) == env.realm.GetIntrinsic(realm.IntrinsicId.WebAssemblyLinkErrorProto))
    ck.That(object.IsStr(env, OwnHiddenProp(env, le, "message"), "bad wasm"))

    // Construct with subclass `newTarget` whose `.prototype` overrides default prototype.
    sub := object.NativeFunction(env, 2, true) else {
        ck.That(false)
        return
    }
    custom_proto := object.NewObj(env) else {
        ck.That(false)
        return
    }
    ck.That(PutProp(env, sub, "prototype", custom_proto))
    re := runtime.Construct(env, sub, [msg][..], sub)
    ck.That(word.IsObject(re) && runtime.GetPrototypeOf(env, word.RefIndex(re)) == custom_proto)
    ck.That(object.IsStr(env, OwnHiddenProp(env, re, "message"), "bad wasm"))

    // Missing BufferSource argument throws TypeError per WebAssembly JS API spec.
    ck.That(object.CallNative(env, 3, word.Undefined, object.NoValues[..]) == word.Exc)
    _ = runtime.TakePending(env)
}

test "W1D WebAssembly CompileError, LinkError, RuntimeError reuse NativeError semantics" (sys: &System) {
    Assert(try object.WithEnv(sys, WasmStubNatives[..], WasmErrorCtorsBody))
}
