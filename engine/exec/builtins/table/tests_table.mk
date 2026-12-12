import oct_object.realm
import oct_object.shape
import oct_sym = oct_object.symbol

/// The intrinsic a row's value names, or none.
LinkTarget(v: PropValue): ?realm.IntrinsicId {
    return match v {
        .Intrinsic(id) { some(id) }
        _ { none }
    }
}

/// The row of `Intrinsics` that makes `id`, or none.
RowFor(id: realm.IntrinsicId): ?IntrinsicRow {
    for row in Intrinsics {
        if row.id == id {
            return some(row)
        }
    }
    return none
}

/// True iff intrinsic `id`'s row is a constructor (ECMA-262 7.2.4 IsConstructor).
IsCtorRow(id: realm.IntrinsicId): bool {
    row := RowFor(id) else {
        return false
    }
    return match row.form {
        .Function(constructor) { constructor }
        _ { false }
    }
}

/// True iff `Props` holds `holder`.`name` with value intrinsic `target` and attributes `attrs`.
HasLink(holder: realm.IntrinsicId, name: str, target: realm.IntrinsicId, attrs: u8): bool {
    for row in Props {
        if n := row.prop.key.NameStr() {
            if row.holder == holder && n == name && row.prop.attrs == attrs {
                if t := LinkTarget(row.prop.value) {
                    if t == target {
                        return true
                    }
                }
            }
        }
    }
    return false
}

/// True iff `Props` holds `holder`.`name` as an accessor with attributes `attrs`.
HasAccessor(holder: realm.IntrinsicId, name: str, attrs: u8): bool {
    for row in Props {
        if n := row.prop.key.NameStr() {
            if row.holder == holder && n == name && row.prop.attrs == attrs {
                match row.prop.value {
                    .Accessor(get: _, set: _) {
                        return true
                    }
                    _ {}
                }
            }
        }
    }
    return false
}

/// True iff `Props` holds `holder`[`sym`] with string `s` and attributes `attrs`.
HasSymText(holder: realm.IntrinsicId, sym: oct_sym.WellKnownId, s: str, attrs: u8): bool {
    for row in Props {
        if row.holder == holder && row.prop.attrs == attrs {
            match row.prop.key {
                .Symbol(id) {
                    if id == sym {
                        match row.prop.value {
                            .String(s: got) {
                                return got == s
                            }
                            _ {}
                        }
                    }
                }
                _ {}
            }
        }
    }
    return false
}

/// True iff `Props` holds `holder`.`name` with `WellKnownSymbol(sym)` and `AttrFixed`.
HasWellKnown(holder: realm.IntrinsicId, name: str, sym: oct_sym.WellKnownId): bool {
    for row in Props {
        if n := row.prop.key.NameStr() {
            if row.holder == holder && n == name && row.prop.attrs == AttrFixed {
                match row.prop.value {
                    .WellKnownSymbol(id) {
                        return id == sym
                    }
                    _ {}
                }
            }
        }
    }
    return false
}

test "L1-70 table: rows ascend and each constructor and its prototype name each other" {
    Assert(Layer() >= 2)
    for i in 1..Intrinsics.Len() {
        Assert(realm.IntrinsicIndex(Intrinsics[i - 1].id) < realm.IntrinsicIndex(Intrinsics[i].id))
    }
    // 1:1 parity between realm.IntrinsicId (0..IntrinsicCount-1) and table.Intrinsics, enforced at compile time in builtins/gens.
    Assert(Intrinsics.Len() == Cast[int](realm.IntrinsicCount))
    Assert(HasLink(realm.IntrinsicId.ArrayIteratorProto, "next", realm.IntrinsicId.ArrayIteratorNext, AttrBuiltin))
    Assert(HasLink(realm.IntrinsicId.MapIteratorProto, "next", realm.IntrinsicId.MapIteratorNext, AttrBuiltin))
    Assert(HasLink(realm.IntrinsicId.SetIteratorProto, "next", realm.IntrinsicId.SetIteratorNext, AttrBuiltin))
    Assert(!IsCtorRow(realm.IntrinsicId.Escape) && !IsCtorRow(realm.IntrinsicId.Unescape))
    Assert(!RowFor(realm.IntrinsicId.IteratorProto).IsNone() && !RowFor(realm.IntrinsicId.ThrowTypeError).IsNone())
    for id in [realm.IntrinsicId.Reflect, realm.IntrinsicId.BigInt, realm.IntrinsicId.RegExp, realm.IntrinsicId.RegExpStringIteratorProto, realm.IntrinsicId.Map, realm.IntrinsicId.Set, realm.IntrinsicId.MapIteratorProto, realm.IntrinsicId.SetIteratorProto, realm.IntrinsicId.WeakMapProto, realm.IntrinsicId.WeakMap, realm.IntrinsicId.WeakSetProto, realm.IntrinsicId.WeakSet, realm.IntrinsicId.WeakRefProto, realm.IntrinsicId.WeakRef, realm.IntrinsicId.FinalizationRegistryProto, realm.IntrinsicId.FinalizationRegistry, realm.IntrinsicId.ArrayBufferProto, realm.IntrinsicId.ArrayBuffer, realm.IntrinsicId.SharedArrayBufferProto, realm.IntrinsicId.SharedArrayBuffer, realm.IntrinsicId.DataViewProto, realm.IntrinsicId.DataView, realm.IntrinsicId.TypedArrayProto, realm.IntrinsicId.TypedArray, realm.IntrinsicId.Int8Array, realm.IntrinsicId.Uint8ClampedArray, realm.IntrinsicId.Float16Array, realm.IntrinsicId.BigInt64Array, realm.IntrinsicId.BigUint64Array, realm.IntrinsicId.Proxy, realm.IntrinsicId.ProxyRevoke, realm.IntrinsicId.Iterator, realm.IntrinsicId.IteratorHelperProto, realm.IntrinsicId.WrapForValidIteratorProto, realm.IntrinsicId.Atomics, realm.IntrinsicId.SuppressedErrorProto, realm.IntrinsicId.SuppressedError, realm.IntrinsicId.DisposableStackProto, realm.IntrinsicId.DisposableStack, realm.IntrinsicId.AsyncDisposableStackProto, realm.IntrinsicId.AsyncDisposableStack, realm.IntrinsicId.DisposeInternal, realm.IntrinsicId.Temporal, realm.IntrinsicId.TemporalNow, realm.IntrinsicId.TemporalInstantProto, realm.IntrinsicId.TemporalInstant, realm.IntrinsicId.TemporalDurationProto, realm.IntrinsicId.TemporalDuration, realm.IntrinsicId.TemporalPlainTimeProto, realm.IntrinsicId.TemporalPlainTime, realm.IntrinsicId.TemporalPlainDateProto, realm.IntrinsicId.TemporalPlainDate, realm.IntrinsicId.TemporalPlainDateTimeProto, realm.IntrinsicId.TemporalPlainDateTime, realm.IntrinsicId.TemporalPlainYearMonthProto, realm.IntrinsicId.TemporalPlainYearMonth, realm.IntrinsicId.TemporalPlainMonthDayProto, realm.IntrinsicId.TemporalPlainMonthDay, realm.IntrinsicId.TemporalZonedDateTimeProto, realm.IntrinsicId.TemporalZonedDateTime, realm.IntrinsicId.ShadowRealmProto, realm.IntrinsicId.ShadowRealm, realm.IntrinsicId.WrappedFunctionCall, realm.IntrinsicId.SharedArray, realm.IntrinsicId.WebAssembly, realm.IntrinsicId.WebAssemblyModuleProto, realm.IntrinsicId.WebAssemblyModule, realm.IntrinsicId.WebAssemblyInstanceProto, realm.IntrinsicId.WebAssemblyInstance, realm.IntrinsicId.WebAssemblyMemoryProto, realm.IntrinsicId.WebAssemblyMemory, realm.IntrinsicId.WebAssemblyTableProto, realm.IntrinsicId.WebAssemblyTable, realm.IntrinsicId.WebAssemblyGlobalProto, realm.IntrinsicId.WebAssemblyGlobal, realm.IntrinsicId.WebAssemblyCompileErrorProto, realm.IntrinsicId.WebAssemblyCompileError, realm.IntrinsicId.WebAssemblyLinkErrorProto, realm.IntrinsicId.WebAssemblyLinkError, realm.IntrinsicId.WebAssemblyRuntimeErrorProto, realm.IntrinsicId.WebAssemblyRuntimeError] {
        Assert(!RowFor(id).IsNone())
    }
    // ECMA-262 20.1.3.1 and its kin: C.prototype is fixed, C.prototype.constructor is C, writable and configurable
    // (ECMA-262 27.1.3.3.2: Iterator.prototype.constructor is a configurable accessor).
    var links := 0
    for row in Props {
        if n := row.prop.key.NameStr() {
            if n == "prototype" {
                proto := LinkTarget(row.prop.value).Must()
                Assert(row.prop.attrs == AttrFixed && IsCtorRow(row.holder))
                if row.holder == realm.IntrinsicId.Iterator {
                    Assert(HasAccessor(proto, "constructor", AttrAccessorBuiltin))
                } else {
                    Assert(HasLink(proto, "constructor", row.holder, AttrBuiltin))
                }
                links = links + 1
            }
        }
    }
    Assert(links == 62)
    Assert(IsCtorRow(realm.IntrinsicId.WebAssemblyModule) && IsCtorRow(realm.IntrinsicId.WebAssemblyInstance) && IsCtorRow(realm.IntrinsicId.WebAssemblyMemory) && IsCtorRow(realm.IntrinsicId.WebAssemblyTable) && IsCtorRow(realm.IntrinsicId.WebAssemblyGlobal))
    Assert(IsCtorRow(realm.IntrinsicId.WebAssemblyCompileError) && IsCtorRow(realm.IntrinsicId.WebAssemblyLinkError) && IsCtorRow(realm.IntrinsicId.WebAssemblyRuntimeError))
    Assert(!IsCtorRow(realm.IntrinsicId.WebAssembly))
    Assert(HasSymText(realm.IntrinsicId.WebAssembly, oct_sym.WellKnownId.ToStringTag, "WebAssembly", shape.AttrConfigurable))
    Assert(HasSymText(realm.IntrinsicId.WebAssemblyMemoryProto, oct_sym.WellKnownId.ToStringTag, "WebAssembly.Memory", shape.AttrConfigurable))
    Assert(IsCtorRow(realm.IntrinsicId.BigInt) && IsCtorRow(realm.IntrinsicId.RegExp) && IsCtorRow(realm.IntrinsicId.Map) && IsCtorRow(realm.IntrinsicId.Set))
    Assert(IsCtorRow(realm.IntrinsicId.WeakMap) && IsCtorRow(realm.IntrinsicId.WeakSet) && IsCtorRow(realm.IntrinsicId.WeakRef) && IsCtorRow(realm.IntrinsicId.FinalizationRegistry))
    Assert(IsCtorRow(realm.IntrinsicId.SuppressedError) && IsCtorRow(realm.IntrinsicId.DisposableStack) && IsCtorRow(realm.IntrinsicId.AsyncDisposableStack) && IsCtorRow(realm.IntrinsicId.TemporalInstant) && IsCtorRow(realm.IntrinsicId.TemporalDuration) && IsCtorRow(realm.IntrinsicId.TemporalPlainTime) && IsCtorRow(realm.IntrinsicId.TemporalPlainDate) && IsCtorRow(realm.IntrinsicId.TemporalPlainDateTime) && IsCtorRow(realm.IntrinsicId.TemporalPlainYearMonth) && IsCtorRow(realm.IntrinsicId.TemporalPlainMonthDay) && IsCtorRow(realm.IntrinsicId.TemporalZonedDateTime) && IsCtorRow(realm.IntrinsicId.ShadowRealm))
    Assert(IsCtorRow(realm.IntrinsicId.Promise) && IsCtorRow(realm.IntrinsicId.ArrayBuffer) && IsCtorRow(realm.IntrinsicId.SharedArrayBuffer) && IsCtorRow(realm.IntrinsicId.DataView) && IsCtorRow(realm.IntrinsicId.TypedArray) && IsCtorRow(realm.IntrinsicId.Proxy) && IsCtorRow(realm.IntrinsicId.Iterator) && IsCtorRow(realm.IntrinsicId.SharedArray))
    for id in [realm.IntrinsicId.Int8Array, realm.IntrinsicId.Uint8Array, realm.IntrinsicId.Uint8ClampedArray, realm.IntrinsicId.Int16Array, realm.IntrinsicId.Uint16Array, realm.IntrinsicId.Int32Array, realm.IntrinsicId.Uint32Array, realm.IntrinsicId.Float16Array, realm.IntrinsicId.Float32Array, realm.IntrinsicId.Float64Array, realm.IntrinsicId.BigInt64Array, realm.IntrinsicId.BigUint64Array] {
        Assert(IsCtorRow(id))
    }
    Assert(!RowFor(realm.IntrinsicId.PromiseInternal).IsNone() && !IsCtorRow(realm.IntrinsicId.PromiseInternal))
    Assert(!RowFor(realm.IntrinsicId.DisposeInternal).IsNone() && !IsCtorRow(realm.IntrinsicId.DisposeInternal))
    Assert(!RowFor(realm.IntrinsicId.WrappedFunctionCall).IsNone() && !IsCtorRow(realm.IntrinsicId.WrappedFunctionCall))
    Assert(!IsCtorRow(realm.IntrinsicId.Atomics) && !IsCtorRow(realm.IntrinsicId.Reflect) && !IsCtorRow(realm.IntrinsicId.ProxyRevoke))
    Assert(!IsCtorRow(realm.IntrinsicId.ParseInt) && !IsCtorRow(realm.IntrinsicId.FunctionProto))
    // Annex B's aliases are the same intrinsic as their originals (B.2.2.15-16, B.2.3.3).
    Assert(HasLink(realm.IntrinsicId.StringProto, "trimLeft", realm.IntrinsicId.StringProtoTrimStart, AttrBuiltin))
    Assert(HasLink(realm.IntrinsicId.StringProto, "trimRight", realm.IntrinsicId.StringProtoTrimEnd, AttrBuiltin))
    Assert(HasLink(realm.IntrinsicId.DateProto, "toGMTString", realm.IntrinsicId.DateProtoToUtcString, AttrBuiltin))
    // Well-known symbols on %Symbol% and [Symbol.toStringTag] tags.
    Assert(HasWellKnown(realm.IntrinsicId.Symbol, "iterator", oct_sym.WellKnownId.Iterator))
    Assert(HasWellKnown(realm.IntrinsicId.Symbol, "dispose", oct_sym.WellKnownId.Dispose))
    Assert(HasWellKnown(realm.IntrinsicId.Symbol, "asyncDispose", oct_sym.WellKnownId.AsyncDispose))
    Assert(HasSymText(realm.IntrinsicId.Atomics, oct_sym.WellKnownId.ToStringTag, "Atomics", shape.AttrConfigurable))
    Assert(HasSymText(realm.IntrinsicId.WeakMapProto, oct_sym.WellKnownId.ToStringTag, "WeakMap", shape.AttrConfigurable))
    Assert(HasSymText(realm.IntrinsicId.DisposableStackProto, oct_sym.WellKnownId.ToStringTag, "DisposableStack", shape.AttrConfigurable))
    Assert(HasSymText(realm.IntrinsicId.ShadowRealmProto, oct_sym.WellKnownId.ToStringTag, "ShadowRealm", shape.AttrConfigurable))
}

test "L1-70 table: the global object's rows have their expected attributes" {
    var ctors := 0
    for g in Globals {
        if t := LinkTarget(g.value) {
            Assert(g.attrs == AttrBuiltin)
            if IsCtorRow(t) {
                ctors = ctors + 1
            }
        } else {
            // ECMA-262 19.1: NaN, Infinity and undefined are neither writable, enumerable nor configurable.
            Assert(g.attrs == AttrFixed)
        }
    }
    // Object, Function, Array, String, Number, Boolean, Symbol, Date and the eight error constructors (10a, L-145),
    // plus BigInt, RegExp, Map, Set, WeakMap, WeakSet, WeakRef, FinalizationRegistry, Promise, ArrayBuffer, SharedArrayBuffer,
    // DataView, the 12 TypedArrays, Proxy, Iterator, SuppressedError, DisposableStack, AsyncDisposableStack, ShadowRealm, and SharedArray.
    Assert(ctors == 47)
}
