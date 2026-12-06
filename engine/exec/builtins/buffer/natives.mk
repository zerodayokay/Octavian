// Why: Declares the native descriptor table for `ArrayBuffer`, `SharedArrayBuffer`, `DataView`, and their prototypes.
// What: `Native`, `Natives`.
// How: Maps each constructor static and prototype method/accessor to its intrinsic holder, property name, spec `length`, `runtime.NativeFn`, and polling flag.

import oct_object.realm
import runtime

/// One builtin of the Buffer family: property `name` of intrinsic `holder`, `length`, `call`, and `polls`.
export struct Native {
    export holder: realm.IntrinsicId
    export name: str
    export length: u8
    export call: runtime.NativeFn
    export polls: bool
}

/// A method or accessor of `%ArrayBuffer.prototype%`.
AbProto(name: str, length: u8, call: runtime.NativeFn, polls: bool): Native {
    return Native(holder: realm.IntrinsicId.ArrayBufferProto, name: name, length: length, call: call, polls: polls)
}

/// A method or accessor of `%SharedArrayBuffer.prototype%`.
SabProto(name: str, length: u8, call: runtime.NativeFn, polls: bool): Native {
    return Native(holder: realm.IntrinsicId.SharedArrayBufferProto, name: name, length: length, call: call, polls: polls)
}

/// A method or accessor of `%DataView.prototype%`.
DvProto(name: str, length: u8, call: runtime.NativeFn): Native {
    return Native(holder: realm.IntrinsicId.DataViewProto, name: name, length: length, call: call, polls: false)
}

/// All `ArrayBuffer` and `DataView` constructor, static, getter, and prototype method entry points.
export const Natives: []Native = [
    Native(holder: realm.IntrinsicId.ArrayBuffer, name: "ArrayBuffer", length: 1, call: ArrayBufferConstructor, polls: false),
    Native(holder: realm.IntrinsicId.ArrayBuffer, name: "isView", length: 1, call: ArrayBufferIsView, polls: false),
    Native(holder: realm.IntrinsicId.ArrayBuffer, name: "get [Symbol.species]", length: 0, call: ArrayBufferSpeciesGetter, polls: false),
    AbProto("get byteLength", 0, ArrayBufferProtoByteLength, false),
    AbProto("get detached", 0, ArrayBufferProtoDetached, false),
    AbProto("get maxByteLength", 0, ArrayBufferProtoMaxByteLength, false),
    AbProto("get resizable", 0, ArrayBufferProtoResizable, false),
    AbProto("resize", 1, ArrayBufferProtoResize, false),
    AbProto("slice", 2, ArrayBufferProtoSlice, true),
    AbProto("transfer", 0, ArrayBufferProtoTransfer, true),
    AbProto("transferToFixedLength", 0, ArrayBufferProtoTransferToFixedLength, true),
    Native(holder: realm.IntrinsicId.SharedArrayBuffer, name: "SharedArrayBuffer", length: 1, call: SharedArrayBufferConstructor, polls: false),
    Native(holder: realm.IntrinsicId.SharedArrayBuffer, name: "get [Symbol.species]", length: 0, call: SharedArrayBufferSpeciesGetter, polls: false),
    SabProto("get byteLength", 0, SharedArrayBufferProtoByteLength, false),
    SabProto("get growable", 0, SharedArrayBufferProtoGrowable, false),
    SabProto("grow", 1, SharedArrayBufferProtoGrow, false),
    SabProto("get maxByteLength", 0, SharedArrayBufferProtoMaxByteLength, false),
    SabProto("slice", 2, SharedArrayBufferProtoSlice, true),
    Native(holder: realm.IntrinsicId.DataView, name: "DataView", length: 1, call: DataViewConstructor, polls: false),
    DvProto("get buffer", 0, DataViewProtoBuffer),
    DvProto("get byteLength", 0, DataViewProtoByteLength),
    DvProto("get byteOffset", 0, DataViewProtoByteOffset),
    DvProto("getBigInt64", 1, DataViewProtoGetBigInt64),
    DvProto("getBigUint64", 1, DataViewProtoGetBigUint64),
    DvProto("getFloat16", 1, DataViewProtoGetFloat16),
    DvProto("getFloat32", 1, DataViewProtoGetFloat32),
    DvProto("getFloat64", 1, DataViewProtoGetFloat64),
    DvProto("getInt8", 1, DataViewProtoGetInt8),
    DvProto("getInt16", 1, DataViewProtoGetInt16),
    DvProto("getInt32", 1, DataViewProtoGetInt32),
    DvProto("getUint8", 1, DataViewProtoGetUint8),
    DvProto("getUint16", 1, DataViewProtoGetUint16),
    DvProto("getUint32", 1, DataViewProtoGetUint32),
    DvProto("setBigInt64", 2, DataViewProtoSetBigInt64),
    DvProto("setBigUint64", 2, DataViewProtoSetBigUint64),
    DvProto("setFloat16", 2, DataViewProtoSetFloat16),
    DvProto("setFloat32", 2, DataViewProtoSetFloat32),
    DvProto("setFloat64", 2, DataViewProtoSetFloat64),
    DvProto("setInt8", 2, DataViewProtoSetInt8),
    DvProto("setInt16", 2, DataViewProtoSetInt16),
    DvProto("setInt32", 2, DataViewProtoSetInt32),
    DvProto("setUint8", 2, DataViewProtoSetUint8),
    DvProto("setUint16", 2, DataViewProtoSetUint16),
    DvProto("setUint32", 2, DataViewProtoSetUint32),
]
