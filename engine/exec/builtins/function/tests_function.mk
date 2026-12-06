// Why: Verifies `%Function.prototype%` `call`, `apply`, `bind`, `toString`, and `[Symbol.hasInstance]` behavior and `.name` getter safety.
// What: Three `test` blocks covering `call`/`apply`/`CreateListFromArrayLike`, `bind` length/name nesting and `@@hasInstance`, and `toString` non-invocation of user `.name` getters.
// How: Installs test natives on a `runtime.Env` and exercises them through `runtime.Call`.

import builtins.object
import oct_heap.word
import oct_object.prop
import oct_object.realm
import oct_object.shape
import oct_object.string
import runtime

/// Test natives 0 to 4 are the methods; 5 sums its int32 arguments; 6 throws if ever invoked (getter guard).
const Natives: [7]runtime.NativeFn = [ApplyNative, BindNative, CallNative, ToStringNative, HasInstanceNative, Sum, ThrowGetter]

ThrowGetter(env: mut runtime.Env, fp: u64): word.Value {
    _ = fp
    return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "name getter must never be called by Function.prototype.toString")
}

Sum(env: mut runtime.Env, fp: u64): word.Value {
    var total: i32 = 0
    this := runtime.ThisArg(&*env, fp)
    if word.IsInt32(this) {
        total = word.UnboxInt32(this) * 100
    }
    for i in 0..runtime.ArgCount(&*env, fp) {
        v := runtime.Arg(&*env, fp, i)
        if word.IsInt32(v) {
            total += word.UnboxInt32(v)
        }
    }
    return word.BoxInt32(total)
}

/// The builtin function of native 5 named "sum" with `length` 3 (CreateBuiltinFunction).
SumFunction(env: mut runtime.Env): word.Value {
    name := object.Atom(env, "sum") else {
        return word.Exc
    }
    return runtime.NewBuiltinFunction(env, env.natives.Index(5), name, 3, false) else { word.Exc }
}

CallApplyBody(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
    _ = a
    sum := SumFunction(env)
    one := word.BoxInt32(1)
    two := word.BoxInt32(2)
    // call: `this` is its first argument, the rest are the arguments.
    ck.That(object.CallNative(env, 2, sum, [one, two, word.BoxInt32(3)][..]) == word.BoxInt32(105))
    ck.That(object.ThrewOf(env, object.CallNative(env, 2, word.Null, [one][..]), realm.IntrinsicId.TypeErrorProto))
    // apply: the elements of an array-like; undefined and null pass none; a primitive list is a TypeError.
    list := object.CreateArrayFromList(env, [two, word.BoxInt32(4)][..])
    ck.That(object.CallNative(env, 0, sum, [word.Undefined, list][..]) == word.BoxInt32(6))
    ck.That(object.CallNative(env, 0, sum, [two, word.Null][..]) == word.BoxInt32(200))
    ck.That(object.ThrewOf(env, object.CallNative(env, 0, sum, [word.Undefined, one][..]), realm.IntrinsicId.TypeErrorProto))
    ck.That(object.ThrewOf(env, object.CallNative(env, 0, one, object.NoValues[..]), realm.IntrinsicId.TypeErrorProto))
}

test "L1-71 Function.prototype.call and apply (ECMA-262 20.2.3.1, 20.2.3.3, 7.3.19)" (sys: &System) {
    Assert(try object.WithEnv(sys, Natives[..], CallApplyBody))
}

BindBody(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
    _ = a
    sum := SumFunction(env)
    // bind(this 1, 10): calls add the bound argument first; `length` is 3 - 1 and `name` "bound sum".
    bound := object.CallNative(env, 1, sum, [word.BoxInt32(1), word.BoxInt32(10)][..])
    ck.That(word.IsObject(bound) && runtime.Call(env, bound, word.Undefined, [word.BoxInt32(5)][..]) == word.BoxInt32(115))
    ck.That(runtime.GenericGetNamed(env, bound, env.names.length) == word.BoxInt32(2))
    ck.That(object.IsStr(env, runtime.GenericGetNamed(env, bound, env.names.name), "bound sum"))
    // Binding more arguments than `length` gives 0; binding a bound function nests the names.
    many := object.CallNative(env, 1, sum, [word.Undefined, word.BoxInt32(1), word.BoxInt32(2), word.BoxInt32(3), word.BoxInt32(4)][..])
    ck.That(runtime.GenericGetNamed(env, many, env.names.length) == word.BoxInt32(0))
    again := object.CallNative(env, 1, bound, object.NoValues[..])
    ck.That(object.IsStr(env, runtime.GenericGetNamed(env, again, env.names.name), "bound bound sum"))
    ck.That(object.ThrewOf(env, object.CallNative(env, 1, word.True, object.NoValues[..]), realm.IntrinsicId.TypeErrorProto))
    // toString: the NativeFunction form; a TypeError on a non-callable.
    ck.That(object.IsStr(env, object.CallNative(env, 3, sum, object.NoValues[..]), "function sum() { [native code] }"))
    ck.That(object.ThrewOf(env, object.CallNative(env, 3, word.Null, object.NoValues[..]), realm.IntrinsicId.TypeErrorProto))
    // @@hasInstance: OrdinaryHasInstance over the constructor's `prototype`.
    ctor := object.NativeFunction(env, 5, true) else {
        ck.That(false)
        return
    }
    p := object.NewObj(env) else {
        ck.That(false)
        return
    }
    proto_atom := env.names.prototype
    ck.That(!word.IsSentinel(runtime.GenericDefineNamed(env, ctor, proto_atom, p)))
    child := object.OrdinaryObjectCreate(env, p)
    ck.That(object.CallNative(env, 4, ctor, [child][..]) == word.True && object.CallNative(env, 4, ctor, [p][..]) == word.False)
    ck.That(object.CallNative(env, 4, word.BoxInt32(1), [child][..]) == word.False)
}

test "L1-71 Function.prototype.bind, toString and @@hasInstance (ECMA-262 20.2.3.2, 20.2.3.5, 20.2.3.6)" (sys: &System) {
    Assert(try object.WithEnv(sys, Natives[..], BindBody))
}

ToStringNoGetterBody(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
    _ = a
    f := SumFunction(env)
    getter := object.NativeFunction(env, 6, false) else {
        ck.That(false)
        return
    }
    // Redefine `.name` as an accessor getter that throws if invoked.
    name_pk := prop.AtomPropertyKey(env.s.Cells(), env.names.name)
    desc := runtime.PropertyDescriptor(
        present: runtime.DescGet | runtime.DescConfigurable,
        attrs: shape.AttrConfigurable,
        value: word.Undefined,
        get: getter,
        set: word.Undefined,
    )
    ck.That(runtime.DefineOwnProperty(env, word.RefIndex(f), name_pk, &desc) == word.True)
    // Function.prototype.toString MUST NOT invoke the `.name` getter (ECMA-262 20.2.3.5)!
    got := object.CallNative(env, 3, f, object.NoValues[..])
    ck.That(object.IsStr(env, got, "function () { [native code] }"))
    // Bound function (whose own `.name` is `"bound sum"`) also never emits invalid syntax.
    f2 := SumFunction(env)
    bound := object.CallNative(env, 1, f2, [word.Undefined][..])
    ck.That(object.IsStr(env, object.CallNative(env, 3, bound, object.NoValues[..]), "function () { [native code] }"))
}

test "O07A Function.prototype.toString never invokes user .name getters (ECMA-262 20.2.3.5)" (sys: &System) {
    Assert(try object.WithEnv(sys, Natives[..], ToStringNoGetterBody))
}
