// Why: Define the declarative native metadata table for all Iterator, `%Iterator.prototype%`, `%IteratorHelperPrototype%`, and `%WrapForValidIteratorPrototype%` builtins.
// What: `NativeHolder`, `Native`, and `Natives`.
// How: Pairs each builtin method or accessor with its target intrinsic holder, arity `length`, `runtime.NativeFn` entrypoint, and interrupt-polling flag.

import runtime

/// Target intrinsic holder for an Iterator family builtin row.
export enum NativeHolder {
    /// `%Iterator%` constructor.
    Iterator
    /// `%Iterator.prototype%` (already `realm.IntrinsicId.IteratorProto`).
    IteratorProto
    /// `%IteratorHelperPrototype%`.
    IteratorHelperProto
    /// `%WrapForValidIteratorPrototype%`.
    WrapForValidIteratorProto
}

/// One builtin of the Iterator family: property `name` of intrinsic `holder`, `length`, `call`, and `polls`.
export struct Native {
    export holder: NativeHolder
    export name: str
    export length: u8
    export call: runtime.NativeFn
    export polls: bool
}

/// A method of `%Iterator.prototype%`.
Proto(name: str, length: u8, call: runtime.NativeFn, polls: bool): Native {
    return Native(holder: NativeHolder.IteratorProto, name: name, length: length, call: call, polls: polls)
}

/// All Iterator, `%Iterator.prototype%`, `%IteratorHelperPrototype%`, and `%WrapForValidIteratorPrototype%` natives.
export const Natives: []Native = [
    Native(holder: NativeHolder.Iterator, name: "Iterator", length: 0, call: IteratorConstructor, polls: false),
    Native(holder: NativeHolder.Iterator, name: "concat", length: 0, call: IteratorConcat, polls: true),
    Native(holder: NativeHolder.Iterator, name: "from", length: 1, call: IteratorFrom, polls: false),
    Native(holder: NativeHolder.Iterator, name: "zip", length: 1, call: IteratorZip, polls: true),
    Native(holder: NativeHolder.Iterator, name: "zipKeyed", length: 1, call: IteratorZipKeyed, polls: true),
    Native(holder: NativeHolder.WrapForValidIteratorProto, name: "next", length: 0, call: WrapForValidIteratorNext, polls: false),
    Native(holder: NativeHolder.WrapForValidIteratorProto, name: "return", length: 0, call: WrapForValidIteratorReturn, polls: false),
    Native(holder: NativeHolder.IteratorHelperProto, name: "next", length: 0, call: IteratorHelperNext, polls: true),
    Native(holder: NativeHolder.IteratorHelperProto, name: "return", length: 0, call: IteratorHelperReturn, polls: false),
    Proto("get constructor", 0, IteratorProtoConstructorGet, false),
    Proto("set constructor", 1, IteratorProtoConstructorSet, false),
    Proto("chunks", 1, IteratorProtoChunks, false),
    Proto("drop", 1, IteratorProtoDrop, false),
    Proto("every", 1, IteratorProtoEvery, true),
    Proto("filter", 1, IteratorProtoFilter, false),
    Proto("find", 1, IteratorProtoFind, true),
    Proto("flatMap", 1, IteratorProtoFlatMap, false),
    Proto("forEach", 1, IteratorProtoForEach, true),
    Proto("includes", 1, IteratorProtoIncludes, true),
    Proto("join", 1, IteratorProtoJoin, true),
    Proto("map", 1, IteratorProtoMap, false),
    Proto("reduce", 1, IteratorProtoReduce, true),
    Proto("some", 1, IteratorProtoSome, true),
    Proto("take", 1, IteratorProtoTake, false),
    Proto("toArray", 0, IteratorProtoToArray, true),
    Proto("windows", 1, IteratorProtoWindows, false),
    Proto("[Symbol.dispose]", 0, IteratorProtoDispose, false),
    Proto("[Symbol.iterator]", 0, IteratorProtoSymbolIterator, false),
    Proto("get [Symbol.toStringTag]", 0, IteratorProtoToStringTagGet, false),
    Proto("set [Symbol.toStringTag]", 1, IteratorProtoToStringTagSet, false),
]
