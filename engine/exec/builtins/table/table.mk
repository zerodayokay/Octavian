import builtins
import builtins.array
import builtins.atomics
import builtins.bigint
import builtins.buffer
import builtins.collections
import builtins.date
import builtins.dispose
import builtins.errors
import builtins.function
import builtins.global
import builtins.intl
import builtins.iterator
import builtins.json
import builtins.math
import builtins.number
import builtins.object
import builtins.promise
import builtins.proxy
import builtins.regexp
import builtins.shadowrealm
import builtins.string
import builtins.symbol
import builtins.temporal
import builtins.typedarray
import builtins.wasm
import oct_object.cell
import oct_object.realm
import oct_object.shape
import oct_sym = oct_object.symbol
import runtime
import stdmath = std.math

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + builtins.Layer() + array.Layer() + atomics.Layer() + bigint.Layer() + buffer.Layer() + collections.Layer() + date.Layer() + dispose.Layer() + errors.Layer() + function.Layer() + global.Layer() + intl.Layer() + iterator.Layer() + json.Layer() + math.Layer() + number.Layer() + object.Layer() + promise.Layer() + proxy.Layer() + regexp.Layer() + shadowrealm.Layer() + string.Layer() + symbol.Layer() + temporal.Layer() + typedarray.Layer() + wasm.Layer() + oct_sym.Layer()
}

/// The attributes of a builtin method, of a constructor's global binding and of `constructor` (ECMA-262 18):
/// writable and configurable, not enumerable.
export const AttrBuiltin: u8 = shape.AttrWritable | shape.AttrConfigurable

/// The attributes of a builtin accessor property (ECMA-262 18): configurable, not enumerable.
export const AttrAccessorBuiltin: u8 = shape.AttrConfigurable

/// No attribute: a constructor's `prototype`, and the global `NaN`, `Infinity` and `undefined`.
export const AttrFixed: u8 = 0

/// What an intrinsic is made as (13 1.1, O10).
export enum Form {
    /// An object of instance type `instance_type` (cell.Instance*).
    Object(instance_type: u16)
    /// A builtin function: its `name` and `length` (ECMA-262 18), the native its calls reach (13 1.1's
    /// implementation column, L1-65's native form), and whether it is a constructor.
    Function(name: str, length: u8, call: runtime.NativeFn, constructor: bool)
}

/// One intrinsic object: the row makes intrinsic `id` (L-171), its `[[Prototype]]` an intrinsic or null.
export struct IntrinsicRow {
    export id: realm.IntrinsicId
    export proto: ?realm.IntrinsicId
    export form: Form
}

/// A property's value (13 1.1).
export enum PropValue {
    /// Another intrinsic of the same realm.
    Intrinsic(id: realm.IntrinsicId)
    /// A Number.
    Number(n: f64)
    /// `undefined`.
    Undefined
    /// A builtin method: a builtin function object, no constructor, named as its property, calling native `call`,
    /// of `length`; `polls` when its loop grows with its input (1.4, BI3).
    Method(call: runtime.NativeFn, length: u8, polls: bool)
    /// A String: the error prototypes' `name` and `message`, or `[Symbol.toStringTag]` data values.
    String(s: str)
    /// A well-known Symbol value (the static properties on `%Symbol%`).
    WellKnownSymbol(id: oct_sym.WellKnownId)
    /// An accessor property: optional getter (`length` 0, named `"get " + name`) and optional setter (`length` 1,
    /// named `"set " + name`).
    Accessor(get: ?runtime.NativeFn, set: ?runtime.NativeFn)
    /// An accessor property whose getter and/or setter are existing function intrinsics (e.g. `%ThrowTypeError%`).
    IntrinsicAccessor(get: ?realm.IntrinsicId, set: ?realm.IntrinsicId)
    /// A shared-identity alias referencing another own string-keyed property `name` on the same holder.
    Alias(name: str)
    /// A shared-identity alias referencing own string-keyed property `name` on another intrinsic `holder`.
    AliasOf(holder: realm.IntrinsicId, name: str)
    /// A null-prototype unscopables object whose own enumerable data properties `names` are all `true`.
    Unscopables(names: []str)
}

/// A property's key: either a UTF-8 string name or a well-known symbol.
export enum PropKey {
    Name(name: str)
    Symbol(id: oct_sym.WellKnownId)
}

/// Returns the string name if `self` is a string-keyed property, else none.
export PropKey.NameStr(&self): ?str {
    return match *self {
        .Name(name) { some(name) }
        .Symbol(id: _) { none }
    }
}

/// A property of an intrinsic or of the global object: its key, attributes and value.
export struct Prop {
    export key: PropKey
    export attrs: u8
    export value: PropValue
}

/// A property of intrinsic `holder`.
export struct PropRow {
    export holder: realm.IntrinsicId
    export prop: Prop
}

/// An intrinsic object row.
Obj(id: realm.IntrinsicId, proto: realm.IntrinsicId, instance_type: u16): IntrinsicRow {
    return IntrinsicRow(id: id, proto: some(proto), form: Form.Object(instance_type: instance_type))
}

/// A builtin function intrinsic, its `[[Prototype]]` `proto`, calling native `call`.
Fun(id: realm.IntrinsicId, proto: realm.IntrinsicId, name: str, length: u8, call: runtime.NativeFn, constructor: bool): IntrinsicRow {
    return IntrinsicRow(id: id, proto: some(proto), form: Form.Function(name: name, length: length, call: call, constructor: constructor))
}

/// A constructor intrinsic, its `[[Prototype]]` %Function.prototype%.
Ctor(id: realm.IntrinsicId, name: str, length: u8, call: runtime.NativeFn): IntrinsicRow {
    return Fun(id, realm.IntrinsicId.FunctionProto, name, length, call, true)
}

/// A builtin function intrinsic that is no constructor, its `[[Prototype]]` %Function.prototype%.
NonCtor(id: realm.IntrinsicId, name: str, length: u8, call: runtime.NativeFn): IntrinsicRow {
    return Fun(id, realm.IntrinsicId.FunctionProto, name, length, call, false)
}

/// An ordinary object intrinsic.
Ord(id: realm.IntrinsicId, proto: realm.IntrinsicId): IntrinsicRow {
    return Obj(id, proto, cell.InstanceOrdinary)
}

/// Property `name` of `holder` holding intrinsic `target`.
Link(holder: realm.IntrinsicId, name: str, attrs: u8, target: realm.IntrinsicId): PropRow {
    return PropRow(holder: holder, prop: Prop(key: PropKey.Name(name: name), attrs: attrs, value: PropValue.Intrinsic(id: target)))
}

/// A builtin method `name` of `holder` (ECMA-262 18: writable and configurable, not enumerable).
Meth(holder: realm.IntrinsicId, name: str, call: runtime.NativeFn, length: u8, polls: bool): PropRow {
    return PropRow(holder: holder, prop: Prop(key: PropKey.Name(name: name), attrs: AttrBuiltin, value: PropValue.Method(call: call, length: length, polls: polls)))
}

/// A getter-only builtin accessor `name` of `holder` (ECMA-262 18: configurable, not enumerable).
Get(holder: realm.IntrinsicId, name: str, get: runtime.NativeFn): PropRow {
    return PropRow(holder: holder, prop: Prop(key: PropKey.Name(name: name), attrs: AttrAccessorBuiltin, value: PropValue.Accessor(get: some(get), set: none)))
}

/// A getter/setter builtin accessor `name` of `holder` (ECMA-262 18: configurable, not enumerable).
GetSet(holder: realm.IntrinsicId, name: str, get: runtime.NativeFn, set: runtime.NativeFn): PropRow {
    return PropRow(holder: holder, prop: Prop(key: PropKey.Name(name: name), attrs: AttrAccessorBuiltin, value: PropValue.Accessor(get: some(get), set: some(set))))
}

/// A fixed Number property `name` of `holder` (the Number and Math constants).
Const(holder: realm.IntrinsicId, name: str, n: f64): PropRow {
    return PropRow(holder: holder, prop: Prop(key: PropKey.Name(name: name), attrs: AttrFixed, value: PropValue.Number(n: n)))
}

/// A String property `name` of `holder`, writable and configurable (an error prototype's `name` and `message`).
Text(holder: realm.IntrinsicId, name: str, s: str): PropRow from name, s {
    return PropRow(holder: holder, prop: Prop(key: PropKey.Name(name: name), attrs: AttrBuiltin, value: PropValue.String(s: s)))
}

/// A well-known symbol property `name` of `holder` (ECMA-262 20.4.2: fixed).
WellKnown(holder: realm.IntrinsicId, name: str, sym_id: oct_sym.WellKnownId): PropRow {
    return PropRow(holder: holder, prop: Prop(key: PropKey.Name(name: name), attrs: AttrFixed, value: PropValue.WellKnownSymbol(id: sym_id)))
}

/// Symbol-keyed property `sym` of `holder` holding intrinsic `target`.
SymLink(holder: realm.IntrinsicId, sym: oct_sym.WellKnownId, attrs: u8, target: realm.IntrinsicId): PropRow {
    return PropRow(holder: holder, prop: Prop(key: PropKey.Symbol(id: sym), attrs: attrs, value: PropValue.Intrinsic(id: target)))
}

/// A symbol-keyed builtin method `sym` of `holder` with explicit attributes `attrs`.
SymMethAttrs(holder: realm.IntrinsicId, sym: oct_sym.WellKnownId, attrs: u8, call: runtime.NativeFn, length: u8, polls: bool): PropRow {
    return PropRow(holder: holder, prop: Prop(key: PropKey.Symbol(id: sym), attrs: attrs, value: PropValue.Method(call: call, length: length, polls: polls)))
}

/// A symbol-keyed builtin method `sym` of `holder` (ECMA-262 18: writable and configurable, not enumerable).
SymMeth(holder: realm.IntrinsicId, sym: oct_sym.WellKnownId, call: runtime.NativeFn, length: u8, polls: bool): PropRow {
    return SymMethAttrs(holder, sym, AttrBuiltin, call, length, polls)
}

/// A getter-only symbol-keyed builtin accessor `sym` of `holder` (ECMA-262 18: configurable, not enumerable).
SymGet(holder: realm.IntrinsicId, sym: oct_sym.WellKnownId, get: runtime.NativeFn): PropRow {
    return PropRow(holder: holder, prop: Prop(key: PropKey.Symbol(id: sym), attrs: AttrAccessorBuiltin, value: PropValue.Accessor(get: some(get), set: none)))
}

/// A getter/setter symbol-keyed builtin accessor `sym` of `holder` (ECMA-262 18: configurable, not enumerable).
SymGetSet(holder: realm.IntrinsicId, sym: oct_sym.WellKnownId, get: runtime.NativeFn, set: runtime.NativeFn): PropRow {
    return PropRow(holder: holder, prop: Prop(key: PropKey.Symbol(id: sym), attrs: AttrAccessorBuiltin, value: PropValue.Accessor(get: some(get), set: some(set))))
}

/// A symbol-keyed String property `sym` of `holder` (`[Symbol.toStringTag]`: configurable, not writable, not enumerable).
SymText(holder: realm.IntrinsicId, sym: oct_sym.WellKnownId, s: str): PropRow from s {
    return PropRow(holder: holder, prop: Prop(key: PropKey.Symbol(id: sym), attrs: shape.AttrConfigurable, value: PropValue.String(s: s)))
}

/// An accessor property `name` of `holder` whose getter and setter are existing function intrinsics (e.g. `%ThrowTypeError%`).
IntrinsicGetSet(holder: realm.IntrinsicId, name: str, get: realm.IntrinsicId, set: realm.IntrinsicId): PropRow {
    return PropRow(holder: holder, prop: Prop(key: PropKey.Name(name: name), attrs: AttrAccessorBuiltin, value: PropValue.IntrinsicAccessor(get: some(get), set: some(set))))
}

/// Property `name` of `holder` aliasing own property `target_name` on the same holder (exact `===` function identity).
Alias(holder: realm.IntrinsicId, name: str, target_name: str): PropRow {
    return PropRow(holder: holder, prop: Prop(key: PropKey.Name(name: name), attrs: AttrBuiltin, value: PropValue.Alias(name: target_name)))
}

/// Symbol-keyed property `sym` of `holder` aliasing own property `target_name` on the same holder (exact `===` identity).
SymAlias(holder: realm.IntrinsicId, sym: oct_sym.WellKnownId, target_name: str): PropRow {
    return PropRow(holder: holder, prop: Prop(key: PropKey.Symbol(id: sym), attrs: AttrBuiltin, value: PropValue.Alias(name: target_name)))
}

/// Property `name` of `holder` aliasing own property `target_name` on another intrinsic `target_holder`.
AliasOf(holder: realm.IntrinsicId, name: str, target_holder: realm.IntrinsicId, target_name: str): PropRow {
    return PropRow(holder: holder, prop: Prop(key: PropKey.Name(name: name), attrs: AttrBuiltin, value: PropValue.AliasOf(holder: target_holder, name: target_name)))
}

/// Symbol-keyed unscopables object property `sym` of `holder` (ECMA-262 23.1.3.39).
SymUnscopables(holder: realm.IntrinsicId, sym: oct_sym.WellKnownId, attrs: u8, names: []str): PropRow {
    return PropRow(holder: holder, prop: Prop(key: PropKey.Symbol(id: sym), attrs: attrs, value: PropValue.Unscopables(names: names)))
}

/// The property names of `Array.prototype[Symbol.unscopables]` (ECMA-262 23.1.3.39).
export const ArrayUnscopablesNames: []str = [
    "at",
    "copyWithin",
    "entries",
    "fill",
    "find",
    "findIndex",
    "findLast",
    "findLastIndex",
    "flat",
    "flatMap",
    "includes",
    "keys",
    "toReversed",
    "toSorted",
    "toSpliced",
    "values",
]

/// A constructor's `prototype` (fixed) on `ctor`.
ProtoOf(ctor: realm.IntrinsicId, proto: realm.IntrinsicId): PropRow {
    return Link(ctor, "prototype", AttrFixed, proto)
}

/// A prototype's `constructor` on `proto`.
CtorOf(proto: realm.IntrinsicId, ctor: realm.IntrinsicId): PropRow {
    return Link(proto, "constructor", AttrBuiltin, ctor)
}

/// A global binding of intrinsic `target`.
Global(name: str, target: realm.IntrinsicId): Prop {
    return Prop(key: PropKey.Name(name: name), attrs: AttrBuiltin, value: PropValue.Intrinsic(id: target))
}

/// The intrinsics a realm makes, in ascending intrinsic number with no number twice (L-171; the generator checks): those
/// whose builtins exist at the build's milestone (10a, L-145; BI1). A number not here is not made, and its slot of the
/// realm's intrinsic table stays empty; the generator checks that no prototype, property or global names one. A
/// family's milestone adds its intrinsics' rows (L3: BigInt, Reflect, RegExp, the collections, buffers and typed
/// arrays; L6: SharedArrayBuffer). `%Iterator.prototype%` is made without its `Iterator` constructor (L3), since L1's
/// iterator prototypes inherit from it. Every function intrinsic names its native (L1-65), so none calls another's.
export const Intrinsics: []IntrinsicRow = [
    IntrinsicRow(id: realm.IntrinsicId.ObjectProto, proto: none, form: Form.Object(instance_type: cell.InstanceOrdinary)),
    Ctor(realm.IntrinsicId.Object, "Object", 1, object.ObjectNative),
    // ECMA-262 20.2.3: %Function.prototype% is itself a builtin function, no constructor, of length 0 and name "".
    Fun(realm.IntrinsicId.FunctionProto, realm.IntrinsicId.ObjectProto, "", 0, function.FunctionPrototypeNative, false),
    Ctor(realm.IntrinsicId.Function, "Function", 1, function.FunctionNative),
    // ECMA-262 23.1.3: %Array.prototype% is an Array exotic object.
    Obj(realm.IntrinsicId.ArrayProto, realm.IntrinsicId.ObjectProto, cell.InstanceArray),
    Ctor(realm.IntrinsicId.Array, "Array", 1, array.ArrayConstructor),
    Ord(realm.IntrinsicId.ArrayIteratorProto, realm.IntrinsicId.IteratorProto),
    // ECMA-262 22.1.3: %String.prototype% is a String exotic object whose [[StringData]] is "".
    Obj(realm.IntrinsicId.StringProto, realm.IntrinsicId.ObjectProto, cell.InstanceStringWrapper),
    Ctor(realm.IntrinsicId.String, "String", 1, string.StringConstructor),
    Ord(realm.IntrinsicId.StringIteratorProto, realm.IntrinsicId.IteratorProto),
    // ECMA-262 20.3.3: [[BooleanData]] false.
    Obj(realm.IntrinsicId.BooleanProto, realm.IntrinsicId.ObjectProto, cell.InstanceBooleanWrapper),
    Ctor(realm.IntrinsicId.Boolean, "Boolean", 1, number.BooleanNative),
    // ECMA-262 21.1.3: [[NumberData]] +0.
    Obj(realm.IntrinsicId.NumberProto, realm.IntrinsicId.ObjectProto, cell.InstanceNumberWrapper),
    Ctor(realm.IntrinsicId.Number, "Number", 1, number.NumberNative),
    Ord(realm.IntrinsicId.SymbolProto, realm.IntrinsicId.ObjectProto),
    // ECMA-262 20.4.1: Symbol is a constructor that throws on `new`, so it has [[Construct]].
    Ctor(realm.IntrinsicId.Symbol, "Symbol", 0, symbol.SymbolConstructorNative),
    // ECMA-262 21.2.3: %BigInt.prototype% is an ordinary object.
    Ord(realm.IntrinsicId.BigIntProto, realm.IntrinsicId.ObjectProto),
    // ECMA-262 21.2.1: BigInt is a constructor that throws on `new`, so it has [[Construct]].
    Ctor(realm.IntrinsicId.BigInt, "BigInt", 1, bigint.BigIntNative),
    Ord(realm.IntrinsicId.Math, realm.IntrinsicId.ObjectProto),
    Ord(realm.IntrinsicId.Json, realm.IntrinsicId.ObjectProto),
    // ECMA-262 28.1: %Reflect%.
    Ord(realm.IntrinsicId.Reflect, realm.IntrinsicId.ObjectProto),
    Ord(realm.IntrinsicId.DateProto, realm.IntrinsicId.ObjectProto),
    Ctor(realm.IntrinsicId.Date, "Date", 7, date.DateConstructor),
    // ECMA-262 22.2.6, 22.2.9.2: %RegExp.prototype%, %RegExp%, and %RegExpStringIteratorPrototype%.
    Ord(realm.IntrinsicId.RegExpProto, realm.IntrinsicId.ObjectProto),
    Ctor(realm.IntrinsicId.RegExp, "RegExp", 2, regexp.RegExpConstructor),
    Ord(realm.IntrinsicId.RegExpStringIteratorProto, realm.IntrinsicId.IteratorProto),
    Ord(realm.IntrinsicId.ErrorProto, realm.IntrinsicId.ObjectProto),
    Ctor(realm.IntrinsicId.Error, "Error", 1, errors.ErrorNative),
    // ECMA-262 20.5.6.2 and 20.5.6.3: a NativeError constructor's [[Prototype]] is %Error%, its prototype's
    // %Error.prototype%; AggregateError's alike (20.5.7.2, 20.5.7.3).
    Ord(realm.IntrinsicId.EvalErrorProto, realm.IntrinsicId.ErrorProto),
    Fun(realm.IntrinsicId.EvalError, realm.IntrinsicId.Error, "EvalError", 1, errors.EvalErrorNative, true),
    Ord(realm.IntrinsicId.RangeErrorProto, realm.IntrinsicId.ErrorProto),
    Fun(realm.IntrinsicId.RangeError, realm.IntrinsicId.Error, "RangeError", 1, errors.RangeErrorNative, true),
    Ord(realm.IntrinsicId.ReferenceErrorProto, realm.IntrinsicId.ErrorProto),
    Fun(realm.IntrinsicId.ReferenceError, realm.IntrinsicId.Error, "ReferenceError", 1, errors.ReferenceErrorNative, true),
    Ord(realm.IntrinsicId.SyntaxErrorProto, realm.IntrinsicId.ErrorProto),
    Fun(realm.IntrinsicId.SyntaxError, realm.IntrinsicId.Error, "SyntaxError", 1, errors.SyntaxErrorNative, true),
    Ord(realm.IntrinsicId.TypeErrorProto, realm.IntrinsicId.ErrorProto),
    Fun(realm.IntrinsicId.TypeError, realm.IntrinsicId.Error, "TypeError", 1, errors.TypeErrorNative, true),
    Ord(realm.IntrinsicId.UriErrorProto, realm.IntrinsicId.ErrorProto),
    Fun(realm.IntrinsicId.UriError, realm.IntrinsicId.Error, "URIError", 1, errors.UriErrorNative, true),
    Ord(realm.IntrinsicId.AggregateErrorProto, realm.IntrinsicId.ErrorProto),
    Fun(realm.IntrinsicId.AggregateError, realm.IntrinsicId.Error, "AggregateError", 2, errors.AggregateErrorNative, true),
    // ECMA-262 24.1.3, 24.1.5.2: %Map.prototype% and %MapIteratorPrototype% are ordinary objects.
    Ord(realm.IntrinsicId.MapProto, realm.IntrinsicId.ObjectProto),
    Ctor(realm.IntrinsicId.Map, "Map", 0, collections.MapConstructor),
    Ord(realm.IntrinsicId.MapIteratorProto, realm.IntrinsicId.IteratorProto),
    // ECMA-262 24.2.3, 24.2.5.2: %Set.prototype% and %SetIteratorPrototype% are ordinary objects.
    Ord(realm.IntrinsicId.SetProto, realm.IntrinsicId.ObjectProto),
    Ctor(realm.IntrinsicId.Set, "Set", 0, collections.SetConstructor),
    Ord(realm.IntrinsicId.SetIteratorProto, realm.IntrinsicId.IteratorProto),
    // ECMA-262 24.3, 24.4, 26.1, 26.2: WeakMap, WeakSet, WeakRef, FinalizationRegistry.
    Ord(realm.IntrinsicId.WeakMapProto, realm.IntrinsicId.ObjectProto),
    Ctor(realm.IntrinsicId.WeakMap, "WeakMap", 0, collections.WeakMapConstructor),
    Ord(realm.IntrinsicId.WeakSetProto, realm.IntrinsicId.ObjectProto),
    Ctor(realm.IntrinsicId.WeakSet, "WeakSet", 0, collections.WeakSetConstructor),
    Ord(realm.IntrinsicId.WeakRefProto, realm.IntrinsicId.ObjectProto),
    Ctor(realm.IntrinsicId.WeakRef, "WeakRef", 1, collections.WeakRefConstructor),
    Ord(realm.IntrinsicId.FinalizationRegistryProto, realm.IntrinsicId.ObjectProto),
    Ctor(realm.IntrinsicId.FinalizationRegistry, "FinalizationRegistry", 1, collections.FinalizationRegistryConstructor),
    // ECMA-262 25.1.6, 25.1.4: %ArrayBuffer.prototype% and %ArrayBuffer%.
    Ord(realm.IntrinsicId.ArrayBufferProto, realm.IntrinsicId.ObjectProto),
    Ctor(realm.IntrinsicId.ArrayBuffer, "ArrayBuffer", 1, buffer.ArrayBufferConstructor),
    // ECMA-262 25.2.5, 25.2.3: %SharedArrayBuffer.prototype% and %SharedArrayBuffer% (gated on cluster shared_memory, SX18).
    Ord(realm.IntrinsicId.SharedArrayBufferProto, realm.IntrinsicId.ObjectProto),
    Ctor(realm.IntrinsicId.SharedArrayBuffer, "SharedArrayBuffer", 1, buffer.SharedArrayBufferConstructor),
    // ECMA-262 25.3.4, 25.3.2: %DataView.prototype% and %DataView%.
    Ord(realm.IntrinsicId.DataViewProto, realm.IntrinsicId.ObjectProto),
    Ctor(realm.IntrinsicId.DataView, "DataView", 1, buffer.DataViewConstructor),
    // ECMA-262 23.2.3, 23.2.1: %TypedArray.prototype% and %TypedArray%.
    Ord(realm.IntrinsicId.TypedArrayProto, realm.IntrinsicId.ObjectProto),
    Ctor(realm.IntrinsicId.TypedArray, "TypedArray", 0, typedarray.TypedArrayConstructor),
    // ECMA-262 23.2.6, 23.2.5: the 12 concrete TypedArray prototypes and constructors.
    Ord(realm.IntrinsicId.Int8ArrayProto, realm.IntrinsicId.TypedArrayProto),
    Fun(realm.IntrinsicId.Int8Array, realm.IntrinsicId.TypedArray, "Int8Array", 3, typedarray.Int8ArrayConstructor, true),
    Ord(realm.IntrinsicId.Uint8ArrayProto, realm.IntrinsicId.TypedArrayProto),
    Fun(realm.IntrinsicId.Uint8Array, realm.IntrinsicId.TypedArray, "Uint8Array", 3, typedarray.Uint8ArrayConstructor, true),
    Ord(realm.IntrinsicId.Uint8ClampedArrayProto, realm.IntrinsicId.TypedArrayProto),
    Fun(realm.IntrinsicId.Uint8ClampedArray, realm.IntrinsicId.TypedArray, "Uint8ClampedArray", 3, typedarray.Uint8ClampedArrayConstructor, true),
    Ord(realm.IntrinsicId.Int16ArrayProto, realm.IntrinsicId.TypedArrayProto),
    Fun(realm.IntrinsicId.Int16Array, realm.IntrinsicId.TypedArray, "Int16Array", 3, typedarray.Int16ArrayConstructor, true),
    Ord(realm.IntrinsicId.Uint16ArrayProto, realm.IntrinsicId.TypedArrayProto),
    Fun(realm.IntrinsicId.Uint16Array, realm.IntrinsicId.TypedArray, "Uint16Array", 3, typedarray.Uint16ArrayConstructor, true),
    Ord(realm.IntrinsicId.Int32ArrayProto, realm.IntrinsicId.TypedArrayProto),
    Fun(realm.IntrinsicId.Int32Array, realm.IntrinsicId.TypedArray, "Int32Array", 3, typedarray.Int32ArrayConstructor, true),
    Ord(realm.IntrinsicId.Uint32ArrayProto, realm.IntrinsicId.TypedArrayProto),
    Fun(realm.IntrinsicId.Uint32Array, realm.IntrinsicId.TypedArray, "Uint32Array", 3, typedarray.Uint32ArrayConstructor, true),
    Ord(realm.IntrinsicId.Float16ArrayProto, realm.IntrinsicId.TypedArrayProto),
    Fun(realm.IntrinsicId.Float16Array, realm.IntrinsicId.TypedArray, "Float16Array", 3, typedarray.Float16ArrayConstructor, true),
    Ord(realm.IntrinsicId.Float32ArrayProto, realm.IntrinsicId.TypedArrayProto),
    Fun(realm.IntrinsicId.Float32Array, realm.IntrinsicId.TypedArray, "Float32Array", 3, typedarray.Float32ArrayConstructor, true),
    Ord(realm.IntrinsicId.Float64ArrayProto, realm.IntrinsicId.TypedArrayProto),
    Fun(realm.IntrinsicId.Float64Array, realm.IntrinsicId.TypedArray, "Float64Array", 3, typedarray.Float64ArrayConstructor, true),
    Ord(realm.IntrinsicId.BigInt64ArrayProto, realm.IntrinsicId.TypedArrayProto),
    Fun(realm.IntrinsicId.BigInt64Array, realm.IntrinsicId.TypedArray, "BigInt64Array", 3, typedarray.BigInt64ArrayConstructor, true),
    Ord(realm.IntrinsicId.BigUint64ArrayProto, realm.IntrinsicId.TypedArrayProto),
    Fun(realm.IntrinsicId.BigUint64Array, realm.IntrinsicId.TypedArray, "BigUint64Array", 3, typedarray.BigUint64ArrayConstructor, true),
    Ord(realm.IntrinsicId.IteratorProto, realm.IntrinsicId.ObjectProto),
    // ECMA-262 10.2.4.1: %ThrowTypeError% has name "" and length 0 (AttrFixed), and is frozen/non-extensible.
    NonCtor(realm.IntrinsicId.ThrowTypeError, "", 0, ThrowTypeErrorNative),
    NonCtor(realm.IntrinsicId.Eval, "eval", 1, global.EvalNative),
    NonCtor(realm.IntrinsicId.IsFinite, "isFinite", 1, global.IsFiniteNative),
    NonCtor(realm.IntrinsicId.IsNaN, "isNaN", 1, global.IsNaNNative),
    NonCtor(realm.IntrinsicId.ParseFloat, "parseFloat", 1, global.ParseFloatNative),
    NonCtor(realm.IntrinsicId.ParseInt, "parseInt", 2, global.ParseIntNative),
    NonCtor(realm.IntrinsicId.DecodeUri, "decodeURI", 1, global.DecodeUriNative),
    NonCtor(realm.IntrinsicId.DecodeUriComponent, "decodeURIComponent", 1, global.DecodeUriComponentNative),
    NonCtor(realm.IntrinsicId.EncodeUri, "encodeURI", 1, global.EncodeUriNative),
    NonCtor(realm.IntrinsicId.EncodeUriComponent, "encodeURIComponent", 1, global.EncodeUriComponentNative),
    NonCtor(realm.IntrinsicId.ArrayProtoValues, "values", 0, typedarray.ArrayValuesNative),
    NonCtor(realm.IntrinsicId.StringProtoTrimStart, "trimStart", 0, string.StringProtoTrimStart),
    NonCtor(realm.IntrinsicId.StringProtoTrimEnd, "trimEnd", 0, string.StringProtoTrimEnd),
    NonCtor(realm.IntrinsicId.DateProtoToUtcString, "toUTCString", 0, date.DateProtoToUtcString),
    // ECMA-262 27.5.5: %Promise.prototype% is an ordinary object.
    Ord(realm.IntrinsicId.PromiseProto, realm.IntrinsicId.ObjectProto),
    Ctor(realm.IntrinsicId.Promise, "Promise", 1, promise.PromiseConstructor),
    NonCtor(realm.IntrinsicId.PromiseInternal, "", 0, runtime.PromiseInternalNative),
    // ECMA-262 28.2.1, 28.2.2.1: %Proxy% and Proxy revocation native.
    Ctor(realm.IntrinsicId.Proxy, "Proxy", 2, proxy.ProxyConstructor),
    NonCtor(realm.IntrinsicId.ProxyRevoke, "", 0, proxy.ProxyRevokeNative),
    // ECMA-262 27.1.3.1, 27.1.2.1, 27.1.3.2.2.1: %Iterator%, %IteratorHelperPrototype%, %WrapForValidIteratorPrototype%.
    Ctor(realm.IntrinsicId.Iterator, "Iterator", 0, iterator.IteratorConstructor),
    Ord(realm.IntrinsicId.IteratorHelperProto, realm.IntrinsicId.IteratorProto),
    Ord(realm.IntrinsicId.WrapForValidIteratorProto, realm.IntrinsicId.IteratorProto),
    // ECMA-262 25.4: %Atomics%.
    Ord(realm.IntrinsicId.Atomics, realm.IntrinsicId.ObjectProto),
    // ECMA-262 20.5.8, 27.3, 27.4: SuppressedError, DisposableStack, AsyncDisposableStack, and DisposeInternal.
    Ord(realm.IntrinsicId.SuppressedErrorProto, realm.IntrinsicId.ErrorProto),
    Fun(realm.IntrinsicId.SuppressedError, realm.IntrinsicId.Error, "SuppressedError", 3, dispose.SuppressedErrorNative, true),
    Ord(realm.IntrinsicId.DisposableStackProto, realm.IntrinsicId.ObjectProto),
    Ctor(realm.IntrinsicId.DisposableStack, "DisposableStack", 0, dispose.DisposableStackConstructor),
    Ord(realm.IntrinsicId.AsyncDisposableStackProto, realm.IntrinsicId.ObjectProto),
    Ctor(realm.IntrinsicId.AsyncDisposableStack, "AsyncDisposableStack", 0, dispose.AsyncDisposableStackConstructor),
    NonCtor(realm.IntrinsicId.DisposeInternal, "", 0, dispose.DisposeInternalNative),
    // ECMA-Temporal 1, 2, 8: %Temporal%, %Temporal.Now%, %Temporal.Instant.prototype%, and %Temporal.Instant%.
    Ord(realm.IntrinsicId.Temporal, realm.IntrinsicId.ObjectProto),
    Ord(realm.IntrinsicId.TemporalNow, realm.IntrinsicId.ObjectProto),
    Ord(realm.IntrinsicId.TemporalInstantProto, realm.IntrinsicId.ObjectProto),
    Ctor(realm.IntrinsicId.TemporalInstant, "Instant", 1, temporal.TemporalInstantConstructor),
    // ECMA-Temporal 7, 4, 3, 5: Duration, PlainTime, PlainDate, PlainDateTime.
    Ord(realm.IntrinsicId.TemporalDurationProto, realm.IntrinsicId.ObjectProto),
    Ctor(realm.IntrinsicId.TemporalDuration, "Duration", 0, temporal.TemporalDurationConstructor),
    Ord(realm.IntrinsicId.TemporalPlainTimeProto, realm.IntrinsicId.ObjectProto),
    Ctor(realm.IntrinsicId.TemporalPlainTime, "PlainTime", 0, temporal.TemporalPlainTimeConstructor),
    Ord(realm.IntrinsicId.TemporalPlainDateProto, realm.IntrinsicId.ObjectProto),
    Ctor(realm.IntrinsicId.TemporalPlainDate, "PlainDate", 3, temporal.TemporalPlainDateConstructor),
    Ord(realm.IntrinsicId.TemporalPlainDateTimeProto, realm.IntrinsicId.ObjectProto),
    Ctor(realm.IntrinsicId.TemporalPlainDateTime, "PlainDateTime", 3, temporal.TemporalPlainDateTimeConstructor),
    // ECMA-Temporal 9, 10, 6: PlainYearMonth, PlainMonthDay, ZonedDateTime.
    Ord(realm.IntrinsicId.TemporalPlainYearMonthProto, realm.IntrinsicId.ObjectProto),
    Ctor(realm.IntrinsicId.TemporalPlainYearMonth, "PlainYearMonth", 2, temporal.TemporalPlainYearMonthConstructor),
    Ord(realm.IntrinsicId.TemporalPlainMonthDayProto, realm.IntrinsicId.ObjectProto),
    Ctor(realm.IntrinsicId.TemporalPlainMonthDay, "PlainMonthDay", 2, temporal.TemporalPlainMonthDayConstructor),
    Ord(realm.IntrinsicId.TemporalZonedDateTimeProto, realm.IntrinsicId.ObjectProto),
    Ctor(realm.IntrinsicId.TemporalZonedDateTime, "ZonedDateTime", 2, temporal.TemporalZonedDateTimeConstructor),
    // ECMA-262 ShadowRealm: %ShadowRealm.prototype%, %ShadowRealm%, and WrappedFunctionCall.
    Ord(realm.IntrinsicId.ShadowRealmProto, realm.IntrinsicId.ObjectProto),
    Ctor(realm.IntrinsicId.ShadowRealm, "ShadowRealm", 0, shadowrealm.ShadowRealmConstructorNative),
    NonCtor(realm.IntrinsicId.WrappedFunctionCall, "", 0, shadowrealm.WrappedFunctionCallNative),
    // Proposal Shared Structs (`04 5.1`, `L6-28`): %SharedArray% constructor (`experimental_structs` only).
    Ctor(realm.IntrinsicId.SharedArray, "SharedArray", 1, atomics.SharedArrayConstructor),
    // WebAssembly JS API (W1D, L-677): namespace, host constructors, and Error subclasses.
    Ord(realm.IntrinsicId.WebAssembly, realm.IntrinsicId.ObjectProto),
    Ord(realm.IntrinsicId.WebAssemblyModuleProto, realm.IntrinsicId.ObjectProto),
    Ctor(realm.IntrinsicId.WebAssemblyModule, "Module", 1, wasm.WebAssemblyModuleConstructor),
    Ord(realm.IntrinsicId.WebAssemblyInstanceProto, realm.IntrinsicId.ObjectProto),
    Ctor(realm.IntrinsicId.WebAssemblyInstance, "Instance", 1, wasm.WebAssemblyInstanceConstructor),
    Ord(realm.IntrinsicId.WebAssemblyMemoryProto, realm.IntrinsicId.ObjectProto),
    Ctor(realm.IntrinsicId.WebAssemblyMemory, "Memory", 1, wasm.WebAssemblyMemoryConstructor),
    Ord(realm.IntrinsicId.WebAssemblyTableProto, realm.IntrinsicId.ObjectProto),
    Ctor(realm.IntrinsicId.WebAssemblyTable, "Table", 1, wasm.WebAssemblyTableConstructor),
    Ord(realm.IntrinsicId.WebAssemblyGlobalProto, realm.IntrinsicId.ObjectProto),
    Ctor(realm.IntrinsicId.WebAssemblyGlobal, "Global", 1, wasm.WebAssemblyGlobalConstructor),
    Ord(realm.IntrinsicId.WebAssemblyCompileErrorProto, realm.IntrinsicId.ErrorProto),
    Fun(realm.IntrinsicId.WebAssemblyCompileError, realm.IntrinsicId.Error, "CompileError", 1, wasm.WebAssemblyCompileErrorConstructor, true),
    Ord(realm.IntrinsicId.WebAssemblyLinkErrorProto, realm.IntrinsicId.ErrorProto),
    Fun(realm.IntrinsicId.WebAssemblyLinkError, realm.IntrinsicId.Error, "LinkError", 1, wasm.WebAssemblyLinkErrorConstructor, true),
    Ord(realm.IntrinsicId.WebAssemblyRuntimeErrorProto, realm.IntrinsicId.ErrorProto),
    Fun(realm.IntrinsicId.WebAssemblyRuntimeError, realm.IntrinsicId.Error, "RuntimeError", 1, wasm.WebAssemblyRuntimeErrorConstructor, true),
    NonCtor(realm.IntrinsicId.Escape, "escape", 1, string.EscapeNative),
    NonCtor(realm.IntrinsicId.Unescape, "unescape", 1, string.UnescapeNative),
    NonCtor(realm.IntrinsicId.ArrayIteratorNext, "next", 0, typedarray.ArrayIteratorNext),
    NonCtor(realm.IntrinsicId.MapIteratorNext, "next", 0, collections.MapIteratorNext),
    NonCtor(realm.IntrinsicId.SetIteratorNext, "next", 0, collections.SetIteratorNext),
]

/// The global object's properties (ECMA-262 19): L1's constructors, namespaces and functions (10a, L-145), and the
/// value properties. OCTAVIAN: `globalThis` waits for the global object's cell (EX8 keeps no object word yet).
export const Globals: []Prop = [
    // ECMA-262 19.1: the value properties.
    Prop(key: PropKey.Name(name: "Infinity"), attrs: AttrFixed, value: PropValue.Number(n: stdmath.Inf)),
    Prop(key: PropKey.Name(name: "NaN"), attrs: AttrFixed, value: PropValue.Number(n: stdmath.Nan)),
    Prop(key: PropKey.Name(name: "undefined"), attrs: AttrFixed, value: PropValue.Undefined),
    // ECMA-262 19.2: the function properties.
    Global("eval", realm.IntrinsicId.Eval),
    Global("isFinite", realm.IntrinsicId.IsFinite),
    Global("isNaN", realm.IntrinsicId.IsNaN),
    Global("parseFloat", realm.IntrinsicId.ParseFloat),
    Global("parseInt", realm.IntrinsicId.ParseInt),
    Global("decodeURI", realm.IntrinsicId.DecodeUri),
    Global("decodeURIComponent", realm.IntrinsicId.DecodeUriComponent),
    Global("encodeURI", realm.IntrinsicId.EncodeUri),
    Global("encodeURIComponent", realm.IntrinsicId.EncodeUriComponent),
    Global("escape", realm.IntrinsicId.Escape),
    Global("unescape", realm.IntrinsicId.Unescape),
    // ECMA-262 19.3: the constructor properties in L1's scope and L3 wired families.
    Global("AggregateError", realm.IntrinsicId.AggregateError),
    Global("Array", realm.IntrinsicId.Array),
    Global("ArrayBuffer", realm.IntrinsicId.ArrayBuffer),
    Global("AsyncDisposableStack", realm.IntrinsicId.AsyncDisposableStack),
    Global("BigInt", realm.IntrinsicId.BigInt),
    Global("BigInt64Array", realm.IntrinsicId.BigInt64Array),
    Global("BigUint64Array", realm.IntrinsicId.BigUint64Array),
    Global("Boolean", realm.IntrinsicId.Boolean),
    Global("DataView", realm.IntrinsicId.DataView),
    Global("Date", realm.IntrinsicId.Date),
    Global("DisposableStack", realm.IntrinsicId.DisposableStack),
    Global("Error", realm.IntrinsicId.Error),
    Global("EvalError", realm.IntrinsicId.EvalError),
    Global("FinalizationRegistry", realm.IntrinsicId.FinalizationRegistry),
    Global("Float16Array", realm.IntrinsicId.Float16Array),
    Global("Float32Array", realm.IntrinsicId.Float32Array),
    Global("Float64Array", realm.IntrinsicId.Float64Array),
    Global("Function", realm.IntrinsicId.Function),
    Global("Int16Array", realm.IntrinsicId.Int16Array),
    Global("Int32Array", realm.IntrinsicId.Int32Array),
    Global("Int8Array", realm.IntrinsicId.Int8Array),
    Global("Iterator", realm.IntrinsicId.Iterator),
    Global("Map", realm.IntrinsicId.Map),
    Global("Number", realm.IntrinsicId.Number),
    Global("Object", realm.IntrinsicId.Object),
    // ECMA-262 19.3: the L3-38 Promise constructor.
    Global("Promise", realm.IntrinsicId.Promise),
    Global("Proxy", realm.IntrinsicId.Proxy),
    Global("RangeError", realm.IntrinsicId.RangeError),
    Global("ReferenceError", realm.IntrinsicId.ReferenceError),
    Global("RegExp", realm.IntrinsicId.RegExp),
    Global("Set", realm.IntrinsicId.Set),
    Global("ShadowRealm", realm.IntrinsicId.ShadowRealm),
    Global("SharedArray", realm.IntrinsicId.SharedArray),
    Global("SharedArrayBuffer", realm.IntrinsicId.SharedArrayBuffer),
    Global("String", realm.IntrinsicId.String),
    Global("SuppressedError", realm.IntrinsicId.SuppressedError),
    Global("Symbol", realm.IntrinsicId.Symbol),
    Global("SyntaxError", realm.IntrinsicId.SyntaxError),
    Global("TypeError", realm.IntrinsicId.TypeError),
    Global("URIError", realm.IntrinsicId.UriError),
    Global("Uint16Array", realm.IntrinsicId.Uint16Array),
    Global("Uint32Array", realm.IntrinsicId.Uint32Array),
    Global("Uint8Array", realm.IntrinsicId.Uint8Array),
    Global("Uint8ClampedArray", realm.IntrinsicId.Uint8ClampedArray),
    Global("WeakMap", realm.IntrinsicId.WeakMap),
    Global("WeakRef", realm.IntrinsicId.WeakRef),
    Global("WeakSet", realm.IntrinsicId.WeakSet),
    // ECMA-262 19.4: the other properties in L1's scope and L3 wired namespaces.
    Global("Atomics", realm.IntrinsicId.Atomics),
    Global("JSON", realm.IntrinsicId.Json),
    Global("Math", realm.IntrinsicId.Math),
    Global("Reflect", realm.IntrinsicId.Reflect),
    Global("Temporal", realm.IntrinsicId.Temporal),
    Global("WebAssembly", realm.IntrinsicId.WebAssembly),
]
