// Why: Implements `JSON.parse` entry and reviver walk with source text access, plus `JSON.rawJSON` and `JSON.isRawJSON`.
// What: `JsonParse`, `JsonRawJson`, and `JsonIsRawJson`.
// How: Implements ECMA-262 25.5.1–25.5.3, rooting reviver walk levels in `runtime.Temps` and marking raw JSON objects via their dedicated root shape.

import builtins.array
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.prop
import oct_object.realm
import oct_object.shape
import runtime

/// The inline capacity of a raw JSON object's root shape: no other root has it with a null prototype and the Ordinary
/// instance type, so the root marks [[IsRawJSON]].
// OCT: [[IsRawJSON]] is identified by this root shape until `oct_object.cell` gives raw JSON objects their own instance type
// .
const RawInlineCap: u8 = 3

/// JSON.parse's temporaries: the text (then its flattened String), the unfiltered value, its parse record, the root.
const ParseTextCell: u64 = 0
const ParseValueCell: u64 = 1
const ParseRecCell: u64 = 2
const ParseRootCell: u64 = 3
const ParseCells: u64 = 4

// ECMA-262 25.5.2 JSON.parse (sec-json.parse)
/// `JSON.parse(text, reviver)`.
export JsonParse(env: mut runtime.Env, fp: u64): word.Value {
    t := runtime.Reserve(env, fp, 2, ParseCells) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    return Parse(env, fp, &t)
}

/// JSON.parse's steps over its temporaries `t`.
Parse(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1. Let jsonString be ? ToString(text).
    text := runtime.ToString(env, runtime.Arg(&*env, fp, 0))
    if word.IsSentinel(text) {
        return text
    }
    t.Store(mut *env.vs, ParseTextCell, text)
    reviver_v := runtime.Arg(&*env, fp, 1)
    revive := array.IsCallable(env, reviver_v)
    // 2. Let parseResult be ? ParseJSON(jsonString). 3. Let unfiltered be parseResult.[[Value]].
    parsed := ParseText(env, fp, t, ParseTextCell, revive)
    // 4. If IsCallable(reviver) is false, return unfiltered.
    if word.IsSentinel(parsed.v) || !revive {
        return parsed.v
    }
    t.Store(mut *env.vs, ParseValueCell, parsed.v)
    t.Store(mut *env.vs, ParseRecCell, parsed.rec)
    // 5. Let root be OrdinaryObjectCreate(%Object.prototype%). 6. Let rootName be the empty String (the interned
    // `Names.empty`). 7. Perform ! CreateDataPropertyOrThrow(root, rootName, unfiltered).
    root := runtime.OrdinaryCreateFromConstructor(env, word.Undefined, realm.IntrinsicId.ObjectProto)
    if word.IsSentinel(root) {
        return root
    }
    t.Store(mut *env.vs, ParseRootCell, root)
    d := runtime.GenericDefineKeyed(env, t.Load(&*env.vs, ParseRootCell), word.EncodeStringUnchecked(env.names.empty), t.Load(&*env.vs, ParseValueCell))
    if word.IsSentinel(d) {
        return d
    }
    // 8. Let snapshot be CreateJSONParseRecord(parseResult.[[ParseNode]], rootName, unfiltered): made by the parse.
    // 9. Return ? InternalizeJSONProperty(root, rootName, reviver, snapshot).
    return Internalize(env, fp, t.Load(&*env.vs, ParseRootCell), word.EncodeStringUnchecked(env.names.empty), t.Load(&*env.vs, ParseRecCell))
}

/// One reviver level's temporaries: the holder, the property name, its parse record, the value, the context object,
/// and the record's elements or entries (`more`).
const WalkHolder: u64 = 0
const WalkName: u64 = 1
const WalkRec: u64 = 2
const WalkValue: u64 = 3
const WalkContext: u64 = 4
const WalkMore: u64 = 5
const WalkCells: u64 = 6

// ECMA-262 25.5.2.4 InternalizeJSONProperty (sec-internalizejsonproperty)
/// The reviver walk at property `name` (a String) of `holder`, with parse record `rec` (undefined for ~empty~), in
/// JSON.parse's frame at `fp`. Its arguments are stored in a reserved level before anything allocates.
Internalize(env: mut runtime.Env, fp: u64, holder: word.Value, name: word.Value, rec: word.Value): word.Value {
    holder_r := PushJsonRoot(env.root_scope, holder)
    defer holder_r.Pop()
    name_r := PushJsonRoot(env.root_scope, name)
    defer name_r.Pop()
    rec_r := PushJsonRoot(env.root_scope, rec)
    defer rec_r.Pop()
    room := StackRoom(env)
    if word.IsSentinel(room) {
        return room
    }
    t := runtime.Reserve(env, fp, 0, WalkCells) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, WalkHolder, holder_r.Get())
    t.Store(mut *env.vs, WalkName, name_r.Get())
    t.Store(mut *env.vs, WalkRec, rec_r.Get())
    return InternalizeIn(env, fp, &t)
}

/// InternalizeJSONProperty's steps over level `t`.
InternalizeIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1. Let value be ? Get(holder, name).
    value := runtime.GenericGetKeyed(env, t.Load(&*env.vs, WalkHolder), t.Load(&*env.vs, WalkName))
    if word.IsSentinel(value) {
        return value
    }
    t.Store(mut *env.vs, WalkValue, value)
    // 2. Let context be OrdinaryObjectCreate(%Object.prototype%).
    context := runtime.OrdinaryCreateFromConstructor(env, word.Undefined, realm.IntrinsicId.ObjectProto)
    if word.IsSentinel(context) {
        return context
    }
    t.Store(mut *env.vs, WalkContext, context)
    // 3. If parseRecord is a JSON Parse Record and SameValue(parseRecord.[[Value]], value) is true: a. If value is not
    // an Object: i-iv. Perform ! CreateDataPropertyOrThrow(context, "source", the source text). b-c. Its elements and
    // entries. 4. Else, both are empty.
    s := SourceText(env, t)
    if word.IsSentinel(s) {
        return s
    }
    // 5. If value is an Object: the elements or the entries, each revived (ReviveChildren).
    if word.IsObject(t.Load(&*env.vs, WalkValue)) {
        r := ReviveChildren(env, fp, t)
        if word.IsSentinel(r) {
            return r
        }
    }
    // 6. Return ? Call(reviver, holder, « name, value, context »).
    args := [t.Load(&*env.vs, WalkName), t.Load(&*env.vs, WalkValue), t.Load(&*env.vs, WalkContext)]
    return runtime.Call(env, runtime.Arg(&*env, fp, 1), t.Load(&*env.vs, WalkHolder), &args)
}

/// 25.5.2.4 steps 3 and 4 over level `t`: when the parse record still matches the value, a primitive's source text
/// becomes the context's `source`, and an object's records go to WalkMore; True, or a sentinel.
SourceText(env: mut runtime.Env, t: &runtime.Temps): word.Value {
    rec := t.Load(&*env.vs, WalkRec)
    if !word.IsObject(rec) {
        return word.True
    }
    // The record is an array this parse made, read by its lattice store: no getter runs, nothing allocates.
    first := array.GetIndex(env, rec, 0)
    value := t.Load(&*env.vs, WalkValue)
    if !(runtime.SameValue(mut *env.s, first, value) else { false }) {
        return word.True
    }
    t.Store(mut *env.vs, WalkMore, array.GetIndex(env, t.Load(&*env.vs, WalkRec), 1))
    if word.IsObject(t.Load(&*env.vs, WalkValue)) {
        return word.True
    }
    source := array.Atom(env, "source") else {
        return word.Exc
    }
    r := runtime.GenericDefineNamed(env, t.Load(&*env.vs, WalkContext), source, t.Load(&*env.vs, WalkMore))
    t.Store(mut *env.vs, WalkMore, word.Undefined)
    return r
}

/// ReviveChildren's temporaries: the key list (an object's), the current key and its parse record.
const ChildKeys: u64 = 0
const ChildKey: u64 = 1
const ChildRec: u64 = 2
const ChildCells: u64 = 3

/// 25.5.2.4 step 5 for the object value of level `t`: each element (an array) or each enumerable own String key (an
/// object) revived, a result of undefined deleting the property and any other defining it, neither throwing when
/// refused.
ReviveChildren(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    c := runtime.Reserve(env, fp, 0, ChildCells) else {
        return word.Exc
    }
    defer runtime.Release(env, c)
    // a. Let isArray be ? IsArray(value).
    is_array := array.IsArrayStatus(env, t.Load(&*env.vs, WalkValue))
    if word.IsSentinel(is_array) {
        return is_array
    }
    return if is_array == word.True { ReviveElements(env, fp, t, &c) } else { ReviveEntries(env, fp, t, &c) }
}

/// Step 5.b: the elements of the array value of level `t`, with children's temporaries `c`.
ReviveElements(env: mut runtime.Env, fp: u64, t: &runtime.Temps, c: &runtime.Temps): word.Value {
    // i. Let elementRecordsLength be the number of elements in elementRecords. ii. Let length be ?
    // LengthOfArrayLike(value).
    more := t.Load(&*env.vs, WalkMore)
    records_len := if word.IsObject(more) { u64(array.ArrayLen(env, word.RefIndex(more))) } else { 0 }
    len := array.LengthOf(env, t.Load(&*env.vs, WalkValue)) else {
        return word.Exc
    }
    // iii-iv. For each index below length: the element's record when one exists, then revive.
    for i in 0..len {
        key := IndexKeyString(env, i)
        if word.IsSentinel(key) {
            return key
        }
        c.Store(mut *env.vs, ChildKey, key)
        erec := if i < records_len { array.GetIndex(env, t.Load(&*env.vs, WalkMore), i) } else { word.Undefined }
        c.Store(mut *env.vs, ChildRec, erec)
        r := ReviveOne(env, fp, t, c)
        if word.IsSentinel(r) {
            return r
        }
    }
    return word.True
}

/// Step 5.c: the enumerable own String keys of the object value of level `t`, with children's temporaries `c`.
ReviveEntries(env: mut runtime.Env, fp: u64, t: &runtime.Temps, c: &runtime.Temps): word.Value {
    // i. Let keys be ? EnumerableOwnProperties(value, key). ii. For each String P of keys: the entry record whose
    // [[Key]] is P, else ~empty~; then revive.
    keys := EnumerableKeys(env, fp, t.Load(&*env.vs, WalkValue))
    if word.IsSentinel(keys) {
        return keys
    }
    c.Store(mut *env.vs, ChildKeys, keys)
    n := u64(array.ArrayLen(env, word.RefIndex(keys)))
    for i in 0..n {
        c.Store(mut *env.vs, ChildKey, array.GetIndex(env, c.Load(&*env.vs, ChildKeys), i))
        more := t.Load(&*env.vs, WalkMore)
        erec := if word.IsObject(more) { runtime.GenericGetKeyed(env, more, c.Load(&*env.vs, ChildKey)) } else { word.Undefined }
        if word.IsSentinel(erec) {
            return erec
        }
        c.Store(mut *env.vs, ChildRec, erec)
        r := ReviveOne(env, fp, t, c)
        if word.IsSentinel(r) {
            return r
        }
    }
    return word.True
}

/// One child, the key and record in `c` of the value of level `t`: "Let newElement be ? InternalizeJSONProperty(value,
/// P, reviver, record). If newElement is undefined, perform ? value.[[Delete]](P). Else, perform ?
/// CreateDataProperty(value, P, newElement)."
ReviveOne(env: mut runtime.Env, fp: u64, t: &runtime.Temps, c: &runtime.Temps): word.Value {
    v := Internalize(env, fp, t.Load(&*env.vs, WalkValue), c.Load(&*env.vs, ChildKey), c.Load(&*env.vs, ChildRec))
    if word.IsSentinel(v) {
        return v
    }
    if word.IsUndefined(v) {
        d := runtime.GenericDeleteKeyed(env, t.Load(&*env.vs, WalkValue), c.Load(&*env.vs, ChildKey), false)
        return if word.IsSentinel(d) { d } else { word.True }
    }
    // The new element waits in ChildRec (the record is used) while the key's property key is made, which may intern.
    c.Store(mut *env.vs, ChildRec, v)
    key := c.Load(&*env.vs, ChildKey)
    pk := (prop.ToPropertyKey(mut *env.s, env.atoms, key) else {
        return runtime.InternalIn(env)
    }) else {
        return runtime.InternalIn(env)
    }
    r := runtime.DefineOwnProperty(env, word.RefIndex(t.Load(&*env.vs, WalkValue)), pk, &runtime.DataDescriptor(c.Load(&*env.vs, ChildRec), shape.AttrDefaultData))
    return if word.IsSentinel(r) { r } else { word.True }
}

/// JSON.rawJSON's temporaries: the String, then the object made for it.
const RawText: u64 = 0
const RawObject: u64 = 1
const RawCells: u64 = 2

// ECMA-262 25.5.3 JSON.rawJSON (sec-json.rawjson)
/// `JSON.rawJSON(text)`.
export JsonRawJson(env: mut runtime.Env, fp: u64): word.Value {
    t := runtime.Reserve(env, fp, 1, RawCells) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    return RawJson(env, fp, &t)
}

/// JSON.rawJSON's steps over its temporaries `t`.
RawJson(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1. Let jsonString be ? ToString(text).
    s := runtime.ToString(env, runtime.Arg(&*env, fp, 0))
    if word.IsSentinel(s) {
        return s
    }
    t.Store(mut *env.vs, RawText, s)
    // 2. If jsonString is the empty String, throw a SyntaxError. 3. Its first code unit must be a-z, 0-9, `"` or `-`.
    // 4. Its last code unit must be a-z, 0-9 or `"`.
    if !RawEdgesOk(env, t.Load(&*env.vs, RawText)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.SyntaxError, "Invalid value for JSON.rawJSON")
    }
    // 5. Let parseResult be ? ParseJSON(jsonString). 6. Assert: its value is a String, Number, Boolean or null.
    parsed := ParseText(env, fp, t, RawText, false)
    if word.IsSentinel(parsed.v) {
        return parsed.v
    }
    // 7. Let internalSlotsList be « [[IsRawJSON]] ». 8. Let obj be OrdinaryObjectCreate(null, internalSlotsList).
    // 9. Perform ! CreateDataPropertyOrThrow(obj, "rawJSON", jsonString). 10. Perform ! SetIntegrityLevel(obj, frozen).
    // 11. Return obj.
    return NewRawJson(env, t)
}

/// True when String `s` is non-empty and its first and last code units are ones 25.5.3 steps 2 to 4 accept.
RawEdgesOk(env: mut runtime.Env, s: word.Value): bool {
    idx := word.RefIndex(s)
    units := u64(env.s.Cells().Units(idx))
    if units == 0 {
        return false
    }
    first := env.s.CharCodeAt(idx, 0) else { none }
    last := env.s.CharCodeAt(idx, units - 1) else { none }
    f := first else { 0 }
    l := last else { 0 }
    return (IsLowerOrDigit(f) || f == 0x22 || f == 0x2D) && (IsLowerOrDigit(l) || l == 0x22)
}

/// True for an ASCII lowercase letter or digit code unit.
IsLowerOrDigit(u: u16): bool {
    return (u >= 0x61 && u <= 0x7A) || (u >= 0x30 && u <= 0x39)
}

/// A frozen object with a null prototype whose one property `rawJSON` is the String in temporary RawText of `t`, on
/// the raw JSON root (RawInlineCap); the object waits in RawObject while its property is defined.
NewRawJson(env: mut runtime.Env, t: &runtime.Temps): word.Value {
    sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceOrdinary, realm.ProtoNull, RawInlineCap, 0, env.realm.Subspace(), 0)) else {
        return runtime.InternalIn(env)
    }
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    o := closure.NewObjectCell(mut h, sid, &rec, elements.KindPackedInt32, &closure.NoSlots) else {
        return runtime.InternalIn(env)
    }
    t.Store(mut *env.vs, RawObject, word.EncodeObjectUnchecked(o.idx))
    // The key is interned last, so nothing allocates between the interning and the define that names it.
    atom := RawJsonAtom(env)
    d := runtime.GenericDefineNamed(env, t.Load(&*env.vs, RawObject), atom, t.Load(&*env.vs, RawText))
    if word.IsSentinel(d) {
        return d
    }
    var h2 := runtime.HeapOf(mut *env.s)
    idx := word.RefIndex(t.Load(&*env.vs, RawObject))
    prop.SetIntegrity(mut h2, env.ss, env.agent, idx, shape.EdgeFreeze) else {
        return runtime.InternalIn(env)
    }
    return t.Load(&*env.vs, RawObject)
}

/// The atom `rawJSON`.
RawJsonAtom(env: mut runtime.Env): u32 {
    return array.Atom(env, "rawJSON") else { 0 }
}

/// True when `v` is a raw JSON object ([[IsRawJSON]]): an Ordinary object with a null prototype on a shape of
/// RawInlineCap inline slots holding one property.
IsRawJson(env: mut runtime.Env, v: word.Value): bool {
    if !word.IsObject(v) {
        return false
    }
    v_r := PushJsonRoot(env.root_scope, v)
    defer v_r.Pop()
    var h := runtime.HeapOf(mut *env.s)
    rec := env.ss.GetShape(h.ShapeId(word.RefIndex(v_r.Get())))
    return rec.instance_type == cell.InstanceOrdinary && rec.inline_cap == RawInlineCap && rec.prototype == realm.ProtoNull && rec.prop_count == 1 && (rec.flags & shape.ShapeFlagFrozen) != 0
}

// ECMA-262 25.5.1 JSON.isRawJSON (sec-json.israwjson)
/// `JSON.isRawJSON(O)`.
export JsonIsRawJson(env: mut runtime.Env, fp: u64): word.Value {
    // 1. If O is an Object and O has an [[IsRawJSON]] internal slot, return true. 2. Return false.
    return word.BoxBool(IsRawJson(env, runtime.Arg(&*env, fp, 0)))
}
