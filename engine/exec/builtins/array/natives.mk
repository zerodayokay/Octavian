// Why: Declares the descriptor table mapping `Array` constructor and `%Array.prototype%` entries to their native implementations.
// What: `Native`, `Natives`.
// How: Lists each builtin's intrinsic holder, JS property name, spec `length`, `runtime.NativeFn`, and interrupt-polling flag in static table order.

import oct_object.realm
import runtime

/// One builtin of the family: property `name` of intrinsic `holder`, of `length`, calling `call`; `polls` when its
/// loop grows with its input.
export struct Native {
    export holder: realm.IntrinsicId
    export name: str
    export length: u8
    export call: runtime.NativeFn
    export polls: bool
}

/// A method of %Array.prototype%.
Proto(name: str, length: u8, call: runtime.NativeFn, polls: bool): Native {
    return Native(holder: realm.IntrinsicId.ArrayProto, name: name, length: length, call: call, polls: polls)
}

/// A static of %Array%.
Static(name: str, length: u8, call: runtime.NativeFn, polls: bool): Native {
    return Native(holder: realm.IntrinsicId.Array, name: name, length: length, call: call, polls: polls)
}

/// The family's builtins: %Array% itself first, then its statics, then %Array.prototype%'s methods.
export const Natives: []Native = [
    Native(holder: realm.IntrinsicId.Array, name: "Array", length: 1, call: ArrayConstructor, polls: false),
    Static("from", 1, ArrayFrom, true),
    Static("isArray", 1, ArrayIsArray, false),
    Static("of", 0, ArrayOf, false),
    Proto("at", 1, ArrayAt, false),
    Proto("concat", 1, ArrayConcat, true),
    Proto("copyWithin", 2, ArrayCopyWithin, true),
    Proto("every", 1, ArrayEvery, true),
    Proto("fill", 1, ArrayFill, true),
    Proto("filter", 1, ArrayFilter, true),
    Proto("find", 1, ArrayFind, true),
    Proto("findIndex", 1, ArrayFindIndex, true),
    Proto("findLast", 1, ArrayFindLast, true),
    Proto("findLastIndex", 1, ArrayFindLastIndex, true),
    Proto("flat", 0, ArrayFlat, true),
    Proto("flatMap", 1, ArrayFlatMap, true),
    Proto("forEach", 1, ArrayForEach, true),
    Proto("includes", 1, ArrayIncludes, true),
    Proto("indexOf", 1, ArrayIndexOf, true),
    Proto("join", 1, ArrayJoin, true),
    Proto("lastIndexOf", 1, ArrayLastIndexOf, true),
    Proto("map", 1, ArrayMap, true),
    Proto("pop", 0, ArrayPop, false),
    Proto("push", 1, ArrayPush, false),
    Proto("reduce", 1, ArrayReduce, true),
    Proto("reduceRight", 1, ArrayReduceRight, true),
    Proto("reverse", 0, ArrayReverse, true),
    Proto("shift", 0, ArrayShift, true),
    Proto("slice", 2, ArraySlice, true),
    Proto("some", 1, ArraySome, true),
    Proto("sort", 1, ArraySort, true),
    Proto("splice", 2, ArraySplice, true),
    Proto("toLocaleString", 0, ArrayToLocaleString, true),
    Proto("toReversed", 0, ArrayToReversed, true),
    Proto("toSorted", 1, ArrayToSorted, true),
    Proto("toSpliced", 2, ArrayToSpliced, true),
    Proto("toString", 0, ArrayToString, false),
    Proto("unshift", 1, ArrayUnshift, true),
    Proto("with", 2, ArrayWith, true),
]
