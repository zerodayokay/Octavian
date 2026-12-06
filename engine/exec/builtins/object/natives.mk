// Why: Expose the `Object` constructor, non-scratch static methods, and `%Object.prototype%` methods as `runtime.NativeFn` entrypoints.
// What: `ObjectNative`, `DefinePropertyNative`, `FreezeNative`, `SealNative`, `FromEntriesNative`, `GetOwnPropertyDescriptorNative`, `GetPrototypeOfNative`, `GroupByNative`, `HasOwnNative`, `IsNative`, `IsExtensibleNative`, `PreventExtensionsNative`, `SetPrototypeOfNative`, `HasOwnPropertyNative`, `IsPrototypeOfNative`, `PropertyIsEnumerableNative`, `ToLocaleStringNative`, `ObjectToStringNative`, `ValueOfNative`, `ProtoGetterNative`, `ProtoSetterNative`, `DefineGetterNative`, `DefineSetterNative`, `LookupGetterNative`, and `LookupSetterNative`.
// How: Unpacks frame arguments and delegates to `statics.mk`, `enumerate.mk`, or `proto.mk`, reserving `runtime.Temps` via `runtime.WithTemps` whenever values must survive GC or script calls.

import oct_heap.word
import runtime

/// The native of Object (20.1.1.1).
export ObjectNative(env: mut runtime.Env, fp: u64): word.Value {
    return ObjectConstructor(env, runtime.NewTargetArg(&*env, fp), runtime.CalleeArg(&*env, fp), runtime.Arg(&*env, fp, 0))
}

/// The native of Object.defineProperty.
export DefinePropertyNative(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 3, DpCells, DefineProperty)
}

/// The native of Object.freeze.
export FreezeNative(env: mut runtime.Env, fp: u64): word.Value {
    return FreezeObject(env, fp, Level.Frozen)
}

/// The native of Object.seal.
export SealNative(env: mut runtime.Env, fp: u64): word.Value {
    return FreezeObject(env, fp, Level.Sealed)
}

/// The native of Object.fromEntries.
export FromEntriesNative(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, FeCells, FromEntries)
}

/// The native of Object.getOwnPropertyDescriptor.
export GetOwnPropertyDescriptorNative(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, GdCells, GetOwnPropertyDescriptor)
}

/// The native of Object.getPrototypeOf.
export GetPrototypeOfNative(env: mut runtime.Env, fp: u64): word.Value {
    return GetPrototypeOf(env, runtime.Arg(&*env, fp, 0))
}

/// The native of Object.groupBy.
export GroupByNative(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, GbCells, GroupBy)
}

/// The native of Object.hasOwn.
export HasOwnNative(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, 1, HasOwn)
}

/// The native of Object.is.
export IsNative(env: mut runtime.Env, fp: u64): word.Value {
    return Is(env, runtime.Arg(&*env, fp, 0), runtime.Arg(&*env, fp, 1))
}

/// The native of Object.isExtensible.
export IsExtensibleNative(env: mut runtime.Env, fp: u64): word.Value {
    return IsExtensible(env, runtime.Arg(&*env, fp, 0))
}

/// The native of Object.preventExtensions.
export PreventExtensionsNative(env: mut runtime.Env, fp: u64): word.Value {
    return PreventExtensions(env, fp)
}

/// The native of Object.setPrototypeOf.
export SetPrototypeOfNative(env: mut runtime.Env, fp: u64): word.Value {
    return SetPrototypeOf(env, fp)
}

/// The native of Object.prototype.hasOwnProperty.
export HasOwnPropertyNative(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, 1, HasOwnPropertyMethod)
}

/// The native of Object.prototype.isPrototypeOf.
export IsPrototypeOfNative(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, 1, IsPrototypeOf)
}

/// The native of Object.prototype.propertyIsEnumerable.
export PropertyIsEnumerableNative(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, 1, PropertyIsEnumerable)
}

/// The native of Object.prototype.toLocaleString.
export ToLocaleStringNative(env: mut runtime.Env, fp: u64): word.Value {
    return ToLocaleString(env, fp)
}

/// The native of Object.prototype.toString.
export ObjectToStringNative(env: mut runtime.Env, fp: u64): word.Value {
    return ObjectToString(env, runtime.ThisArg(&*env, fp))
}

/// The native of Object.prototype.valueOf.
export ValueOfNative(env: mut runtime.Env, fp: u64): word.Value {
    return ValueOf(env, runtime.ThisArg(&*env, fp))
}

/// The native of the getter of Object.prototype.__proto__.
export ProtoGetterNative(env: mut runtime.Env, fp: u64): word.Value {
    return ProtoGetter(env, runtime.ThisArg(&*env, fp))
}

/// The native of the setter of Object.prototype.__proto__.
export ProtoSetterNative(env: mut runtime.Env, fp: u64): word.Value {
    return ProtoSetter(env, fp)
}

/// The native of Object.prototype.__defineGetter__.
export DefineGetterNative(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, 1, DefineGetterIn)
}

DefineGetterIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    return DefineAccessor(env, fp, t, true)
}

/// The native of Object.prototype.__defineSetter__.
export DefineSetterNative(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, 1, DefineSetterIn)
}

DefineSetterIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    return DefineAccessor(env, fp, t, false)
}

/// The native of Object.prototype.__lookupGetter__.
export LookupGetterNative(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, LaCells, LookupGetterIn)
}

LookupGetterIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    return LookupAccessor(env, fp, t, true)
}

/// The native of Object.prototype.__lookupSetter__.
export LookupSetterNative(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, LaCells, LookupSetterIn)
}

LookupSetterIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    return LookupAccessor(env, fp, t, false)
}
