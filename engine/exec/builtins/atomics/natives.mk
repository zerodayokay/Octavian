// Why: Declares the descriptor table mapping `%Atomics%` methods to their native functions and intrinsic holder metadata.
// What: `NativeHolder`, `Native`, `Natives`.
// How: Lists all 14 standard `Atomics` functions in ECMA-262 25.4 order with spec arity and polling flags.

import runtime

/// Target intrinsic holder for an Atomics family builtin row.
export enum NativeHolder {
    /// `%Atomics%` namespace object.
    Atomics
}

/// One builtin of the Atomics family: property `name` of `holder`, `length`, `call`, and `polls`.
export struct Native {
    export holder: NativeHolder
    export name: str
    export length: u8
    export call: runtime.NativeFn
    export polls: bool
}

Method(name: str, length: u8, call: runtime.NativeFn): Native {
    return Native(holder: NativeHolder.Atomics, name: name, length: length, call: call, polls: false)
}

/// All `%Atomics%` method entries in ECMA-262 25.4 order.
export const Natives: []Native = [
    Method("add", 3, AtomicsAdd),
    Method("and", 3, AtomicsAnd),
    Method("compareExchange", 4, AtomicsCompareExchange),
    Method("exchange", 3, AtomicsExchange),
    Method("isLockFree", 1, AtomicsIsLockFree),
    Method("load", 2, AtomicsLoad),
    Method("notify", 3, AtomicsNotify),
    Method("or", 3, AtomicsOr),
    Method("pause", 0, AtomicsPause),
    Method("store", 3, AtomicsStore),
    Method("sub", 3, AtomicsSub),
    Method("wait", 4, AtomicsWait),
    Method("waitAsync", 4, AtomicsWaitAsync),
    Method("xor", 3, AtomicsXor),
]
