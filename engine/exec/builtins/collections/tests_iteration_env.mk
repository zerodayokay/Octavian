// Why: Collection tests should use the same iterator protocol as a full runtime.
// What: Install the shipping Array, String and self-returning iterator methods.
// How: The small fixtures register these functions after their own callbacks.
// Both strong and weak constructors now receive real iterable inputs.

import builtins.iterator
import jsstr = builtins.string
import builtins.typedarray
import oct_heap.word
import oct_object.realm
import oct_object.string
import runtime

const FixtureArrayValues: u32 = 0
const FixtureArrayNext: u32 = 1
const FixtureStringValues: u32 = 2
const FixtureStringNext: u32 = 3
const FixtureSelf: u32 = 4
const FixtureIterations: [5]runtime.NativeFn = [
    typedarray.ArrayValuesNative, typedarray.ArrayIteratorNext,
    jsstr.StringProtoSymbolIterator, jsstr.StringIteratorNext, iterator.IteratorProtoSymbolIterator,
]

SetIterMethod(env: mut runtime.Env, holder: realm.IntrinsicId, method: word.Value): bool {
    key := word.EncodeSymbolUnchecked(env.names.iterator)
    obj := env.realm.GetIntrinsic(holder)
    return !word.IsSentinel(runtime.GenericDefineKeyed(env, obj, key, method))
}

InstallTestIterators(env: mut runtime.Env, base: u32): string.HeapError!bool {
    if !word.IsObject(env.realm.GetIntrinsic(realm.IntrinsicId.IteratorProto)) {
        ip := try NewPlain(env, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto))
        if !env.realm.SetIntrinsic(realm.IntrinsicId.IteratorProto, word.EncodeObjectUnchecked(ip)) {
            return false
        }
    }
    for id in [realm.IntrinsicId.ArrayIteratorProto, realm.IntrinsicId.StringIteratorProto] {
        p := try NewPlain(env, realm.EncodeIntrinsicProto(realm.IntrinsicId.IteratorProto))
        if !env.realm.SetIntrinsic(id, word.EncodeObjectUnchecked(p)) {
            return false
        }
    }
    if !SetIterMethod(env, realm.IntrinsicId.IteratorProto, try FnObj(env, base +% FixtureSelf, false)) ||
        !SetIterMethod(env, realm.IntrinsicId.ArrayProto, try FnObj(env, base +% FixtureArrayValues, false)) ||
        !SetIterMethod(env, realm.IntrinsicId.StringProto, try FnObj(env, base +% FixtureStringValues, false)) {
        return false
    }
    an := try FnObj(env, base +% FixtureArrayNext, false)
    if !SetProp(env, env.realm.GetIntrinsic(realm.IntrinsicId.ArrayIteratorProto), "next", an) {
        return false
    }
    sn := try FnObj(env, base +% FixtureStringNext, false)
    return SetProp(env, env.realm.GetIntrinsic(realm.IntrinsicId.StringIteratorProto), "next", sn)
}
