import protector

/// Number of intrinsic slots, one per `IntrinsicId` (L-171).
export const IntrinsicCount: u32 = 163

/// The intrinsic numbers, a handwritten dense enum (L-171): `oct_front.lumen` names them in its operands, the realm's
/// intrinsic table is indexed by them, and L1-70 extends them with every intrinsic the builtin table installs: the
/// holder objects and the well-known function intrinsics, never one number per builtin function, since each number is
/// also a chain cell below `protector.DynamicCellBase` (VC2). New numbers are appended, never renumbered. A realm makes
/// only the intrinsics its build's table lists (13 1.1, BI1); a later milestone's number keeps an empty slot until then.
/// The tag is the index: `u32(id)`, and `Cast[IntrinsicId]` back after a range check (IntrinsicFromIndex).
export enum IntrinsicId: u8 {
    /// `%Object.prototype%` (index 0).
    ObjectProto
    /// `%Object%` (index 1).
    Object
    /// `%Function.prototype%` (index 2).
    FunctionProto
    /// `%Function%` (index 3).
    Function
    /// `%Array.prototype%` (index 4).
    ArrayProto
    /// `%Array%` (index 5).
    Array
    /// `%ArrayIteratorPrototype%` (index 6).
    ArrayIteratorProto
    /// `%String.prototype%` (index 7).
    StringProto
    /// `%String%` (index 8).
    String
    /// `%StringIteratorPrototype%` (index 9).
    StringIteratorProto
    /// `%Boolean.prototype%` (index 10).
    BooleanProto
    /// `%Boolean%` (index 11).
    Boolean
    /// `%Number.prototype%` (index 12).
    NumberProto
    /// `%Number%` (index 13).
    Number
    /// `%Symbol.prototype%` (index 14).
    SymbolProto
    /// `%Symbol%` (index 15).
    Symbol
    /// `%BigInt.prototype%` (index 16).
    BigIntProto
    /// `%BigInt%` (index 17).
    BigInt
    /// `%Math%` (index 18).
    Math
    /// `%JSON%` (index 19).
    Json
    /// `%Reflect%` (index 20).
    Reflect
    /// `%Date.prototype%` (index 21).
    DateProto
    /// `%Date%` (index 22).
    Date
    /// `%RegExp.prototype%` (index 23).
    RegExpProto
    /// `%RegExp%` (index 24).
    RegExp
    /// `%RegExpStringIteratorPrototype%` (index 25).
    RegExpStringIteratorProto
    /// `%Error.prototype%` (index 26).
    ErrorProto
    /// `%Error%` (index 27).
    Error
    /// `%EvalError.prototype%` (index 28).
    EvalErrorProto
    /// `%EvalError%` (index 29).
    EvalError
    /// `%RangeError.prototype%` (index 30).
    RangeErrorProto
    /// `%RangeError%` (index 31).
    RangeError
    /// `%ReferenceError.prototype%` (index 32).
    ReferenceErrorProto
    /// `%ReferenceError%` (index 33).
    ReferenceError
    /// `%SyntaxError.prototype%` (index 34).
    SyntaxErrorProto
    /// `%SyntaxError%` (index 35).
    SyntaxError
    /// `%TypeError.prototype%` (index 36).
    TypeErrorProto
    /// `%TypeError%` (index 37).
    TypeError
    /// `%URIError.prototype%` (index 38).
    UriErrorProto
    /// `%URIError%` (index 39).
    UriError
    /// `%AggregateError.prototype%` (index 40).
    AggregateErrorProto
    /// `%AggregateError%` (index 41).
    AggregateError
    /// `%Map.prototype%` (index 42).
    MapProto
    /// `%Map%` (index 43).
    Map
    /// `%MapIteratorPrototype%` (index 44).
    MapIteratorProto
    /// `%Set.prototype%` (index 45).
    SetProto
    /// `%Set%` (index 46).
    Set
    /// `%SetIteratorPrototype%` (index 47).
    SetIteratorProto
    /// `%WeakMap.prototype%` (index 48).
    WeakMapProto
    /// `%WeakMap%` (index 49).
    WeakMap
    /// `%WeakSet.prototype%` (index 50).
    WeakSetProto
    /// `%WeakSet%` (index 51).
    WeakSet
    /// `%WeakRef.prototype%` (index 52).
    WeakRefProto
    /// `%WeakRef%` (index 53).
    WeakRef
    /// `%FinalizationRegistry.prototype%` (index 54).
    FinalizationRegistryProto
    /// `%FinalizationRegistry%` (index 55).
    FinalizationRegistry
    /// `%ArrayBuffer.prototype%` (index 56).
    ArrayBufferProto
    /// `%ArrayBuffer%` (index 57).
    ArrayBuffer
    /// `%SharedArrayBuffer.prototype%` (index 58).
    SharedArrayBufferProto
    /// `%SharedArrayBuffer%` (index 59).
    SharedArrayBuffer
    /// `%DataView.prototype%` (index 60).
    DataViewProto
    /// `%DataView%` (index 61).
    DataView
    /// `%TypedArray.prototype%` (index 62).
    TypedArrayProto
    /// `%TypedArray%` (index 63).
    TypedArray
    /// `%Int8Array.prototype%` (index 64).
    Int8ArrayProto
    /// `%Int8Array%` (index 65).
    Int8Array
    /// `%Uint8Array.prototype%` (index 66).
    Uint8ArrayProto
    /// `%Uint8Array%` (index 67).
    Uint8Array
    /// `%Uint8ClampedArray.prototype%` (index 68).
    Uint8ClampedArrayProto
    /// `%Uint8ClampedArray%` (index 69).
    Uint8ClampedArray
    /// `%Int16Array.prototype%` (index 70).
    Int16ArrayProto
    /// `%Int16Array%` (index 71).
    Int16Array
    /// `%Uint16Array.prototype%` (index 72).
    Uint16ArrayProto
    /// `%Uint16Array%` (index 73).
    Uint16Array
    /// `%Int32Array.prototype%` (index 74).
    Int32ArrayProto
    /// `%Int32Array%` (index 75).
    Int32Array
    /// `%Uint32Array.prototype%` (index 76).
    Uint32ArrayProto
    /// `%Uint32Array%` (index 77).
    Uint32Array
    /// `%Float16Array.prototype%` (index 78).
    Float16ArrayProto
    /// `%Float16Array%` (index 79).
    Float16Array
    /// `%Float32Array.prototype%` (index 80).
    Float32ArrayProto
    /// `%Float32Array%` (index 81).
    Float32Array
    /// `%Float64Array.prototype%` (index 82).
    Float64ArrayProto
    /// `%Float64Array%` (index 83).
    Float64Array
    /// `%BigInt64Array.prototype%` (index 84).
    BigInt64ArrayProto
    /// `%BigInt64Array%` (index 85).
    BigInt64Array
    /// `%BigUint64Array.prototype%` (index 86).
    BigUint64ArrayProto
    /// `%BigUint64Array%` (index 87).
    BigUint64Array
    /// `%Iterator.prototype%`, the [[Prototype]] of every built-in iterator prototype (index 88).
    IteratorProto
    /// `%ThrowTypeError%`, the poison-pill accessor of strict arguments objects (ECMA-262 10.2.4.1) (index 89).
    ThrowTypeError
    /// `%eval%` (index 90).
    Eval
    /// `%isFinite%` (index 91).
    IsFinite
    /// `%isNaN%` (index 92).
    IsNaN
    /// `%parseFloat%`, also `Number.parseFloat` (index 93).
    ParseFloat
    /// `%parseInt%`, also `Number.parseInt` (index 94).
    ParseInt
    /// `%decodeURI%` (index 95).
    DecodeUri
    /// `%decodeURIComponent%` (index 96).
    DecodeUriComponent
    /// `%encodeURI%` (index 97).
    EncodeUri
    /// `%encodeURIComponent%` (index 98).
    EncodeUriComponent
    /// `%Array.prototype.values%`, also `Array.prototype[@@iterator]` and the arguments objects' `@@iterator` (index 99).
    ArrayProtoValues
    /// `%String.prototype.trimStart%`, also `String.prototype.trimLeft` (Annex B) (index 100).
    StringProtoTrimStart
    /// `%String.prototype.trimEnd%`, also `String.prototype.trimRight` (Annex B) (index 101).
    StringProtoTrimEnd
    /// `%Date.prototype.toUTCString%`, also `Date.prototype.toGMTString` (Annex B) (index 102).
    DateProtoToUtcString
    /// `%Promise.prototype%` (ECMA-262 27.5.5) (index 103).
    PromiseProto
    /// `%Promise%` (ECMA-262 27.5.3) (index 104).
    Promise
    /// The engine's promise functions' native, copied into the resolving functions, executors, element and
    /// finally functions and job records (index 105).
    PromiseInternal
    /// `%Proxy%` (ECMA-262 28.2.1) (index 106).
    Proxy
    /// Shared native for `Proxy.revocable` revocation functions (ECMA-262 28.2.2.1 step 4) (index 107).
    ProxyRevoke
    /// `%Iterator%` (ECMA-262 27.1.3.1) (index 108).
    Iterator
    /// `%IteratorHelperPrototype%` (ECMA-262 27.1.2.1) (index 109).
    IteratorHelperProto
    /// `%WrapForValidIteratorPrototype%` (ECMA-262 27.1.3.2.2.1) (index 110).
    WrapForValidIteratorProto
    /// `%Atomics%` (ECMA-262 25.4) (index 111).
    Atomics
    /// `%SuppressedError.prototype%` (ECMA-262 20.5.8.3) (index 112).
    SuppressedErrorProto
    /// `%SuppressedError%` (ECMA-262 20.5.8.2) (index 113).
    SuppressedError
    /// `%DisposableStack.prototype%` (ECMA-262 27.3.3) (index 114).
    DisposableStackProto
    /// `%DisposableStack%` (ECMA-262 27.3.2) (index 115).
    DisposableStack
    /// `%AsyncDisposableStack.prototype%` (ECMA-262 27.4.3) (index 116).
    AsyncDisposableStackProto
    /// `%AsyncDisposableStack%` (ECMA-262 27.4.2) (index 117).
    AsyncDisposableStack
    /// Shared internal native for Explicit Resource Management closures (index 118).
    DisposeInternal
    /// `%Temporal%` namespace object (Temporal 1; index 119).
    Temporal
    /// `%Temporal.Now%` namespace object (Temporal 2; index 120).
    TemporalNow
    /// `%Temporal.Instant.prototype%` (Temporal 8.3; index 121).
    TemporalInstantProto
    /// `%Temporal.Instant%` constructor (Temporal 8.2; index 122).
    TemporalInstant
    /// `%Temporal.Duration.prototype%` (Temporal 7.3; index 123).
    TemporalDurationProto
    /// `%Temporal.Duration%` constructor (Temporal 7.2; index 124).
    TemporalDuration
    /// `%Temporal.PlainTime.prototype%` (Temporal 4.3; index 125).
    TemporalPlainTimeProto
    /// `%Temporal.PlainTime%` constructor (Temporal 4.2; index 126).
    TemporalPlainTime
    /// `%Temporal.PlainDate.prototype%` (Temporal 3.3; index 127).
    TemporalPlainDateProto
    /// `%Temporal.PlainDate%` constructor (Temporal 3.2; index 128).
    TemporalPlainDate
    /// `%Temporal.PlainDateTime.prototype%` (Temporal 5.3; index 129).
    TemporalPlainDateTimeProto
    /// `%Temporal.PlainDateTime%` constructor (Temporal 5.2; index 130).
    TemporalPlainDateTime
    /// `%Temporal.PlainYearMonth.prototype%` (Temporal 9.3; index 131).
    TemporalPlainYearMonthProto
    /// `%Temporal.PlainYearMonth%` constructor (Temporal 9.2; index 132).
    TemporalPlainYearMonth
    /// `%Temporal.PlainMonthDay.prototype%` (Temporal 10.3; index 133).
    TemporalPlainMonthDayProto
    /// `%Temporal.PlainMonthDay%` constructor (Temporal 10.2; index 134).
    TemporalPlainMonthDay
    /// `%Temporal.ZonedDateTime.prototype%` (Temporal 6.3; index 135).
    TemporalZonedDateTimeProto
    /// `%Temporal.ZonedDateTime%` constructor (Temporal 6.2; index 136).
    TemporalZonedDateTime
    /// `%ShadowRealm.prototype%` (ShadowRealm; index 137).
    ShadowRealmProto
    /// `%ShadowRealm%` constructor (ShadowRealm; index 138).
    ShadowRealm
    /// Internal native wrapper target shared by `%WrappedFunction%` exotic callables (index 139).
    WrappedFunctionCall
    /// `%SharedArray%` constructor (`04 5.1`, `experimental_structs` only, index 140).
    SharedArray
    /// `%WebAssembly%` namespace object (WebAssembly JS API, index 141).
    WebAssembly
    /// `%WebAssembly.Module.prototype%` (index 142).
    WebAssemblyModuleProto
    /// `%WebAssembly.Module%` constructor (index 143).
    WebAssemblyModule
    /// `%WebAssembly.Instance.prototype%` (index 144).
    WebAssemblyInstanceProto
    /// `%WebAssembly.Instance%` constructor (index 145).
    WebAssemblyInstance
    /// `%WebAssembly.Memory.prototype%` (index 146).
    WebAssemblyMemoryProto
    /// `%WebAssembly.Memory%` constructor (index 147).
    WebAssemblyMemory
    /// `%WebAssembly.Table.prototype%` (index 148).
    WebAssemblyTableProto
    /// `%WebAssembly.Table%` constructor (index 149).
    WebAssemblyTable
    /// `%WebAssembly.Global.prototype%` (index 150).
    WebAssemblyGlobalProto
    /// `%WebAssembly.Global%` constructor (index 151).
    WebAssemblyGlobal
    /// `%WebAssembly.CompileError.prototype%` (index 152).
    WebAssemblyCompileErrorProto
    /// `%WebAssembly.CompileError%` constructor (index 153).
    WebAssemblyCompileError
    /// `%WebAssembly.LinkError.prototype%` (index 154).
    WebAssemblyLinkErrorProto
    /// `%WebAssembly.LinkError%` constructor (index 155).
    WebAssemblyLinkError
    /// `%WebAssembly.RuntimeError.prototype%` (index 156).
    WebAssemblyRuntimeErrorProto
    /// `%WebAssembly.RuntimeError%` constructor (index 157).
    WebAssemblyRuntimeError
    /// Annex B escape (index 158).
    Escape
    /// Annex B unescape (index 159).
    Unescape
    /// The original next method of %ArrayIteratorPrototype% (index 160).
    ArrayIteratorNext
    /// The original next method of %MapIteratorPrototype% (index 161).
    MapIteratorNext
    /// The original next method of %SetIteratorPrototype% (index 162).
    SetIteratorNext
}

/// Returns `id`'s dense index in `0..IntrinsicCount` (L-171).
export IntrinsicIndex(id: IntrinsicId): u32 {
    return u32(id)
}

/// Returns the intrinsic with dense index `idx`, or none past the last.
export IntrinsicFromIndex(idx: u32): ?IntrinsicId {
    if idx >= IntrinsicCount {
        return none
    }
    // The tags run 0, 1, 2, ... with no gap, and the enum's test checks the last is IntrinsicCount - 1.
    // INVARIANT L-171: idx < IntrinsicCount, and every index below IntrinsicCount is a variant's tag.
    return some(Cast[IntrinsicId](Trunc[u8](idx)))
}

/// Returns intrinsic `id`'s prototype chain cell, `ChainCellBase + p` in every realm (VC2, VC3).
export ChainCellForIntrinsic(id: IntrinsicId): u32 {
    return protector.ChainCellBase +% u32(id)
}
