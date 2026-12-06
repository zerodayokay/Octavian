// Why: Lists the `%JSON%` builtin method descriptors for registration into the realm.
// What: `Native` and `Natives` (`isRawJSON`, `parse`, `rawJSON`, `stringify`).
// How: Pairs each `%JSON%` property name and arity with its `runtime.NativeFn` entry point and whether it polls interrupts.

import oct_object.realm
import runtime

/// One builtin of the family: property `name` of %JSON%, of `length`, calling `call`, and whether `polls` runs interrupt checks.
export struct Native {
    export holder: realm.IntrinsicId
    export name: str
    export length: u8
    export call: runtime.NativeFn
    export polls: bool
}

/// The family's builtins, %JSON%'s methods.
export const Natives: []Native = [
    Native(holder: realm.IntrinsicId.Json, name: "isRawJSON", length: 1, call: JsonIsRawJson, polls: false),
    Native(holder: realm.IntrinsicId.Json, name: "parse", length: 2, call: JsonParse, polls: true),
    Native(holder: realm.IntrinsicId.Json, name: "rawJSON", length: 1, call: JsonRawJson, polls: false),
    Native(holder: realm.IntrinsicId.Json, name: "stringify", length: 3, call: JsonStringify, polls: true),
]
