import oct_object.realm
import oct_sym = oct_object.symbol

// The native ordinal of a builtin: its index in the generated `install.Natives` (gens.EmitInstaller), which the
// cluster registers first, so a builtin function object made by `Install` names function entry
// `runtime.NativeTable.Index(ordinal)`. A compiler that recognizes a builtin by the function index its call
// feedback recorded needs that index for the builtin as installed, never the current
// value of a property a script can overwrite. Mk compares no function values, so the ordinal is found by replaying
// the generator's numbering over the same rows: every `Form.Function` intrinsic in `Intrinsics` order, then each
// property row's natives in `Props` order (one for a method, one per present accessor half; `PropNativeCount` below
// mirrors gens.PropNativeCount), then the global object's. `api/tests_oct_vx27_ordinal.mk` checks each answer
// against the function index of the property a freshly installed realm holds.

/// The natives property value `v` adds to `install.Natives` (gens.PropNatives: a method one, an accessor one per half).
PropNativeCount(v: PropValue): u32 {
    return match v {
        .Method(call: _) { 1 }
        .Accessor(get, set) { (if get.IsSome() { u32(1) } else { 0 }) + (if set.IsSome() { u32(1) } else { 0 }) }
        _ { 0 }
    }
}

/// The number of `Form.Function` intrinsics (the first natives, in `Intrinsics` order).
FunctionIntrinsicCount(): u32 {
    var n: u32 = 0
    for row in Intrinsics {
        match row.form {
            .Function(name: _, length: _, call: _, constructor: _) { n = n +% 1 }
            _ {}
        }
    }
    return n
}

/// The native ordinal of function intrinsic `id` (e.g. `%String%`), or none when the table makes it as an object.
export NativeOrdinalOfIntrinsic(id: realm.IntrinsicId): ?u32 {
    var n: u32 = 0
    for row in Intrinsics {
        match row.form {
            .Function(name: _, length: _, call: _, constructor: _) {
                if row.id == id {
                    return some(n)
                }
                n = n +% 1
            }
            _ {}
        }
    }
    return none
}

/// The native ordinal of the string-keyed method `name` of intrinsic `holder` (e.g. `%Math%.floor`), or none when the
/// table has no such method row.
export NativeOrdinalOfMethod(holder: realm.IntrinsicId, name: str): ?u32 {
    return PropertyOrdinal(holder, name, false)
}

/// Return the installed getter ordinal. A setter, when present, follows it.
export NativeOrdinalOfGetter(holder: realm.IntrinsicId, name: str): ?u32 {
    return PropertyOrdinal(holder, name, true)
}

/// The native getter for Map.prototype.size, used by property caches and Helios.
export const MapSizeOrdinal = NativeOrdinalOfGetter(realm.IntrinsicId.MapProto, "size").Must() fuel 4_000_000
/// The corresponding getter for Set.prototype.size.
export const SetSizeOrdinal = NativeOrdinalOfGetter(realm.IntrinsicId.SetProto, "size").Must() fuel 4_000_000

PropertyOrdinal(holder: realm.IntrinsicId, name: str, getter: bool): ?u32 {
    var n := FunctionIntrinsicCount()
    for row in Props {
        if row.holder == holder {
            if key := row.prop.key.NameStr() {
                if key == name {
                    return match row.prop.value {
                        .Method(call: _, length: _, polls: _) { if getter { none } else { some(n) } }
                        .Accessor(get, set: _) { if getter && get.IsSome() { some(n) } else { none } }
                        _ { none }
                    }
                }
            }
        }
        n = n +% PropNativeCount(row.prop.value)
    }
    return none
}

/// The getter of a symbol-keyed accessor, using the installer's row order.
export NativeOrdinalOfSymbolGetter(holder: realm.IntrinsicId, symbol: oct_sym.WellKnownId): ?u32 {
    return SymbolOrdinal(holder, symbol, true)
}

/// Location of the unbound, self-returning iterator method in the native table.
export const IteratorSelfOrdinal: u32 = SymbolOrdinal(realm.IntrinsicId.IteratorProto, oct_sym.WellKnownId.Iterator, false).Must() fuel 4_000_000

SymbolOrdinal(holder: realm.IntrinsicId, symbol: oct_sym.WellKnownId, getter: bool): ?u32 {
    var n := FunctionIntrinsicCount()
    for row in Props {
        if row.holder == holder {
            match row.prop.key {
                .Symbol(id) {
                    if id == symbol {
                        return match row.prop.value {
                            .Method(call: _, length: _, polls: _) { if getter { none } else { some(n) } }
                            .Accessor(get, set: _) { if getter && get.IsSome() { some(n) } else { none } }
                            _ { none }
                        }
                    }
                }
                _ {}
            }
        }
        n = n +% PropNativeCount(row.prop.value)
    }
    return none
}
