// Why: Builtin table generation needs typed descriptors mapping all concrete TypedArray constructors and %TypedArray.prototype% methods.
//
// What: Native, ConcreteDesc, ConcreteTypedArrays, and Natives.
//
// How: Declaratively pairs each concrete TypedArray kind with its constructor, prototype intrinsic, and element byte width alongside %TypedArray.prototype% rows.

import oct_object.realm
import runtime

/// One builtin of the TypedArray family: property `name` of intrinsic `holder`, `length`, `call`, and `polls`.
export struct Native {
    export holder: realm.IntrinsicId
    export name: str
    export length: u8
    export call: runtime.NativeFn
    export polls: bool
}

/// Descriptor for one of the 12 concrete TypedArray constructors and prototypes.
export struct ConcreteDesc {
    export kind: TypedArrayKind
    export name: str
    export ctor_id: realm.IntrinsicId
    export proto_id: realm.IntrinsicId
    export ctor: runtime.NativeFn
    export bytes_per_element: u8
}

/// A method or accessor of `%TypedArray.prototype%`.
TaProto(name: str, length: u8, call: runtime.NativeFn, polls: bool): Native {
    return Native(holder: realm.IntrinsicId.TypedArrayProto, name: name, length: length, call: call, polls: polls)
}

/// All 12 concrete TypedArray constructor/prototype descriptors.
export const ConcreteTypedArrays: [12]ConcreteDesc = [
    ConcreteDesc(kind: TypedArrayKind.Int8, name: "Int8Array", ctor_id: realm.IntrinsicId.Int8Array, proto_id: realm.IntrinsicId.Int8ArrayProto, ctor: Int8ArrayConstructor, bytes_per_element: 1),
    ConcreteDesc(kind: TypedArrayKind.Uint8, name: "Uint8Array", ctor_id: realm.IntrinsicId.Uint8Array, proto_id: realm.IntrinsicId.Uint8ArrayProto, ctor: Uint8ArrayConstructor, bytes_per_element: 1),
    ConcreteDesc(kind: TypedArrayKind.Uint8Clamped, name: "Uint8ClampedArray", ctor_id: realm.IntrinsicId.Uint8ClampedArray, proto_id: realm.IntrinsicId.Uint8ClampedArrayProto, ctor: Uint8ClampedArrayConstructor, bytes_per_element: 1),
    ConcreteDesc(kind: TypedArrayKind.Int16, name: "Int16Array", ctor_id: realm.IntrinsicId.Int16Array, proto_id: realm.IntrinsicId.Int16ArrayProto, ctor: Int16ArrayConstructor, bytes_per_element: 2),
    ConcreteDesc(kind: TypedArrayKind.Uint16, name: "Uint16Array", ctor_id: realm.IntrinsicId.Uint16Array, proto_id: realm.IntrinsicId.Uint16ArrayProto, ctor: Uint16ArrayConstructor, bytes_per_element: 2),
    ConcreteDesc(kind: TypedArrayKind.Int32, name: "Int32Array", ctor_id: realm.IntrinsicId.Int32Array, proto_id: realm.IntrinsicId.Int32ArrayProto, ctor: Int32ArrayConstructor, bytes_per_element: 4),
    ConcreteDesc(kind: TypedArrayKind.Uint32, name: "Uint32Array", ctor_id: realm.IntrinsicId.Uint32Array, proto_id: realm.IntrinsicId.Uint32ArrayProto, ctor: Uint32ArrayConstructor, bytes_per_element: 4),
    ConcreteDesc(kind: TypedArrayKind.Float16, name: "Float16Array", ctor_id: realm.IntrinsicId.Float16Array, proto_id: realm.IntrinsicId.Float16ArrayProto, ctor: Float16ArrayConstructor, bytes_per_element: 2),
    ConcreteDesc(kind: TypedArrayKind.Float32, name: "Float32Array", ctor_id: realm.IntrinsicId.Float32Array, proto_id: realm.IntrinsicId.Float32ArrayProto, ctor: Float32ArrayConstructor, bytes_per_element: 4),
    ConcreteDesc(kind: TypedArrayKind.Float64, name: "Float64Array", ctor_id: realm.IntrinsicId.Float64Array, proto_id: realm.IntrinsicId.Float64ArrayProto, ctor: Float64ArrayConstructor, bytes_per_element: 8),
    ConcreteDesc(kind: TypedArrayKind.BigInt64, name: "BigInt64Array", ctor_id: realm.IntrinsicId.BigInt64Array, proto_id: realm.IntrinsicId.BigInt64ArrayProto, ctor: BigInt64ArrayConstructor, bytes_per_element: 8),
    ConcreteDesc(kind: TypedArrayKind.BigUint64, name: "BigUint64Array", ctor_id: realm.IntrinsicId.BigUint64Array, proto_id: realm.IntrinsicId.BigUint64ArrayProto, ctor: BigUint64ArrayConstructor, bytes_per_element: 8),
]

/// All `%TypedArray%`, `%TypedArray.prototype%`, `%ArrayIteratorPrototype%`, and 12 concrete TypedArray natives.
export const Natives: []Native = [
    Native(holder: realm.IntrinsicId.TypedArray, name: "TypedArray", length: 0, call: TypedArrayConstructor, polls: false),
    Native(holder: realm.IntrinsicId.TypedArray, name: "from", length: 1, call: TypedArrayFrom, polls: true),
    Native(holder: realm.IntrinsicId.TypedArray, name: "of", length: 0, call: TypedArrayOf, polls: true),
    Native(holder: realm.IntrinsicId.TypedArray, name: "get [Symbol.species]", length: 0, call: TypedArraySpeciesGetter, polls: false),
    TaProto("get buffer", 0, TypedArrayProtoBuffer, false),
    TaProto("get byteLength", 0, TypedArrayProtoByteLength, false),
    TaProto("get byteOffset", 0, TypedArrayProtoByteOffset, false),
    TaProto("get length", 0, TypedArrayProtoLength, false),
    TaProto("get [Symbol.toStringTag]", 0, TypedArrayProtoToStringTag, false),
    TaProto("at", 1, TypedArrayProtoAt, false),
    TaProto("copyWithin", 2, TypedArrayProtoCopyWithin, true),
    TaProto("entries", 0, TypedArrayProtoEntries, false),
    TaProto("every", 1, TypedArrayProtoEvery, true),
    TaProto("fill", 1, TypedArrayProtoFill, true),
    TaProto("filter", 1, TypedArrayProtoFilter, true),
    TaProto("find", 1, TypedArrayProtoFind, true),
    TaProto("findIndex", 1, TypedArrayProtoFindIndex, true),
    TaProto("findLast", 1, TypedArrayProtoFindLast, true),
    TaProto("findLastIndex", 1, TypedArrayProtoFindLastIndex, true),
    TaProto("forEach", 1, TypedArrayProtoForEach, true),
    TaProto("includes", 1, TypedArrayProtoIncludes, true),
    TaProto("indexOf", 1, TypedArrayProtoIndexOf, true),
    TaProto("join", 1, TypedArrayProtoJoin, true),
    TaProto("keys", 0, TypedArrayProtoKeys, false),
    TaProto("lastIndexOf", 1, TypedArrayProtoLastIndexOf, true),
    TaProto("map", 1, TypedArrayProtoMap, true),
    TaProto("reduce", 1, TypedArrayProtoReduce, true),
    TaProto("reduceRight", 1, TypedArrayProtoReduceRight, true),
    TaProto("reverse", 0, TypedArrayProtoReverse, true),
    TaProto("set", 1, TypedArrayProtoSet, true),
    TaProto("slice", 2, TypedArrayProtoSlice, true),
    TaProto("some", 1, TypedArrayProtoSome, true),
    TaProto("sort", 1, TypedArrayProtoSort, true),
    TaProto("subarray", 2, TypedArrayProtoSubarray, false),
    TaProto("toLocaleString", 0, TypedArrayProtoToLocaleString, true),
    TaProto("toReversed", 0, TypedArrayProtoToReversed, true),
    TaProto("toSorted", 1, TypedArrayProtoToSorted, true),
    TaProto("toString", 0, TypedArrayProtoToString, false),
    TaProto("values", 0, TypedArrayProtoValues, false),
    TaProto("[Symbol.iterator]", 0, TypedArrayProtoValues, false),
    TaProto("with", 2, TypedArrayProtoWith, true),
    Native(holder: realm.IntrinsicId.ArrayIteratorProto, name: "next", length: 0, call: ArrayIteratorNext, polls: false),
    Native(holder: realm.IntrinsicId.Int8Array, name: "Int8Array", length: 3, call: Int8ArrayConstructor, polls: true),
    Native(holder: realm.IntrinsicId.Uint8Array, name: "Uint8Array", length: 3, call: Uint8ArrayConstructor, polls: true),
    Native(holder: realm.IntrinsicId.Uint8ClampedArray, name: "Uint8ClampedArray", length: 3, call: Uint8ClampedArrayConstructor, polls: true),
    Native(holder: realm.IntrinsicId.Int16Array, name: "Int16Array", length: 3, call: Int16ArrayConstructor, polls: true),
    Native(holder: realm.IntrinsicId.Uint16Array, name: "Uint16Array", length: 3, call: Uint16ArrayConstructor, polls: true),
    Native(holder: realm.IntrinsicId.Int32Array, name: "Int32Array", length: 3, call: Int32ArrayConstructor, polls: true),
    Native(holder: realm.IntrinsicId.Uint32Array, name: "Uint32Array", length: 3, call: Uint32ArrayConstructor, polls: true),
    Native(holder: realm.IntrinsicId.Float16Array, name: "Float16Array", length: 3, call: Float16ArrayConstructor, polls: true),
    Native(holder: realm.IntrinsicId.Float32Array, name: "Float32Array", length: 3, call: Float32ArrayConstructor, polls: true),
    Native(holder: realm.IntrinsicId.Float64Array, name: "Float64Array", length: 3, call: Float64ArrayConstructor, polls: true),
    Native(holder: realm.IntrinsicId.BigInt64Array, name: "BigInt64Array", length: 3, call: BigInt64ArrayConstructor, polls: true),
    Native(holder: realm.IntrinsicId.BigUint64Array, name: "BigUint64Array", length: 3, call: BigUint64ArrayConstructor, polls: true),
]
