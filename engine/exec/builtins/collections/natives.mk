// Why: Declares the native descriptor table for `Map`, `Set`, their prototypes, and their iterator prototypes.
// What: `Native`, `Natives`.
// How: Maps each intrinsic holder, property name, spec `length`, `runtime.NativeFn`, and polling flag for table installation.

import oct_object.realm
import runtime

/// One builtin of the Collections family: property `name` of intrinsic `holder`, `length`, `call`, and `polls`.
export struct Native {
    export holder: realm.IntrinsicId
    export name: str
    export length: u8
    export call: runtime.NativeFn
    export polls: bool
}

/// A method of %Map.prototype%.
MapProto(name: str, length: u8, call: runtime.NativeFn, polls: bool): Native {
    return Native(holder: realm.IntrinsicId.MapProto, name: name, length: length, call: call, polls: polls)
}

/// A method of %Set.prototype%.
SetProto(name: str, length: u8, call: runtime.NativeFn, polls: bool): Native {
    return Native(holder: realm.IntrinsicId.SetProto, name: name, length: length, call: call, polls: polls)
}

/// All Map, Set, and Collection Iterator native entry points.
export const Natives: []Native = [
    Native(holder: realm.IntrinsicId.Map, name: "Map", length: 0, call: MapConstructor, polls: true),
    Native(holder: realm.IntrinsicId.Map, name: "groupBy", length: 2, call: MapGroupBy, polls: true),
    Native(holder: realm.IntrinsicId.Map, name: "get [Symbol.species]", length: 0, call: MapSpecies, polls: false),
    MapProto("clear", 0, MapProtoClear, false),
    MapProto("delete", 1, MapProtoDelete, false),
    MapProto("entries", 0, MapProtoEntries, false),
    MapProto("forEach", 1, MapProtoForEach, true),
    MapProto("get", 1, MapProtoGet, false),
    MapProto("getOrInsert", 2, MapProtoGetOrInsert, false),
    MapProto("getOrInsertComputed", 2, MapProtoGetOrInsertComputed, true),
    MapProto("has", 1, MapProtoHas, false),
    MapProto("keys", 0, MapProtoKeys, false),
    MapProto("set", 2, MapProtoSet, false),
    MapProto("get size", 0, MapProtoSize, false),
    MapProto("values", 0, MapProtoValues, false),
    Native(holder: realm.IntrinsicId.MapIteratorProto, name: "next", length: 0, call: MapIteratorNext, polls: false),
    Native(holder: realm.IntrinsicId.Set, name: "Set", length: 0, call: SetConstructor, polls: true),
    Native(holder: realm.IntrinsicId.Set, name: "get [Symbol.species]", length: 0, call: SetSpecies, polls: false),
    SetProto("add", 1, SetProtoAdd, false),
    SetProto("clear", 0, SetProtoClear, false),
    SetProto("delete", 1, SetProtoDelete, false),
    SetProto("difference", 1, SetProtoDifference, true),
    SetProto("entries", 0, SetProtoEntries, false),
    SetProto("forEach", 1, SetProtoForEach, true),
    SetProto("has", 1, SetProtoHas, false),
    SetProto("intersection", 1, SetProtoIntersection, true),
    SetProto("isDisjointFrom", 1, SetProtoIsDisjointFrom, true),
    SetProto("isSubsetOf", 1, SetProtoIsSubsetOf, true),
    SetProto("isSupersetOf", 1, SetProtoIsSupersetOf, true),
    SetProto("keys", 0, SetProtoValues, false),
    SetProto("get size", 0, SetProtoSize, false),
    SetProto("symmetricDifference", 1, SetProtoSymmetricDifference, true),
    SetProto("union", 1, SetProtoUnion, true),
    SetProto("values", 0, SetProtoValues, false),
    Native(holder: realm.IntrinsicId.SetIteratorProto, name: "next", length: 0, call: SetIteratorNext, polls: false),
]
