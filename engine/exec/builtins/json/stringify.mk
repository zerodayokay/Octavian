// Why: Implements streaming `JSON.stringify` serialization into an `array.Builder`.
// What: `JsonStringify`.
// How: Implements ECMA-262 25.5.4, resolving `toJSON`, replacer functions, and boxed primitives before emitting keys/elements directly into a rooted builder with cycle detection, stack guards, and periodic polls.

import builtins.array
import oct_base.num
import oct_heap.word
import oct_object.cell
import oct_object.elements
import oct_object.realm
import oct_object.value
import runtime
import std.math

// OCT: the fast path for plain objects (shapes with no `toJSON`, unmodified prototypes) is deferred; every

/// Byte offset of a Boolean, Number or String wrapper's one internal word, its primitive (`runtime`'s
/// OffWrappedValue, which is private).
const OffWrappedValue: u64 = 16

/// Bytes of a wrapper cell up to the end of that word.
const WrappedEnd: u64 = 24

/// The most code units of the gap (25.5.4 steps 6 and 7: at most 10).
const MaxGap: u64 = 10

/// The deepest nesting stringify serializes; deeper is a RangeError, as a stack overflow would be. It bounds
/// the cycle check's linear scans of the stack (step 1) to O(MaxNesting^2) in the worst case.
const MaxNesting: u64 = 10000

/// The record's temporaries: [[Stack]] (an array), [[Gap]] (undefined for none), [[PropertyList]] (undefined for
/// none) and the wrapper (undefined without a replacer, which alone can observe it); the output builder's cells from
/// RecordOut on.
const RecordStack: u64 = 0
const RecordGap: u64 = 1
const RecordList: u64 = 2
const RecordHolder: u64 = 3
const RecordOut: u64 = 4
const RecordCells: u64 = RecordOut + array.BuilderCells

/// A nesting level's temporaries: the key list (an object's), the current key, the value being serialized (Resolve's
/// result replaces the value read), and a `toJSON` method while it is called.
const SerKeys: u64 = 0
const SerKey: u64 = 1
const SerValue: u64 = 2
const SerFn: u64 = 3
const SerCells: u64 = 4

// ECMA-262 25.5.4.1 JSON Serialization Record (sec-json-serialization-record)
/// The serialization's state: the native frame at `fp` (its argument 1 is [[ReplacerFunction]] when `replacer`), the
/// record's temporaries `t` ([[Stack]], `depth` of it in use; [[Indent]] is `depth` copies of [[Gap]]; [[PropertyList]])
/// and the output.
struct State {
    fp: u64
    t: runtime.Temps
    replacer: bool
    depth: u64
    out: array.Builder
    members: u64
}

/// The record's [[Gap]]: a String, or undefined for none.
State.Gap(&self, env: &runtime.Env): word.Value {
    return self.t.Load(&*env.vs, RecordGap)
}

/// The record's [[Stack]] array.
State.Stack(&self, env: &runtime.Env): word.Value {
    return self.t.Load(&*env.vs, RecordStack)
}

/// The holder of the values serialized at the current depth: the object on top of [[Stack]], or the wrapper at depth 0.
State.Holder(&self, env: mut runtime.Env): word.Value {
    if self.depth == 0 {
        return self.t.Load(&*env.vs, RecordHolder)
    }
    var h := runtime.HeapOf(mut *env.s)
    stack := word.RefIndex(self.t.Load(&*env.vs, RecordStack))
    return elements.GetElement(&h, stack, Trunc[u32](self.depth - 1)) else { word.Undefined }
}

// ECMA-262 25.5.4 JSON.stringify (sec-json.stringify)
/// `JSON.stringify(value, replacer, space)`.
export JsonStringify(env: mut runtime.Env, fp: u64): word.Value {
    t := runtime.Reserve(env, fp, 3, RecordCells) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    return Stringify(env, fp, &t)
}

/// JSON.stringify's steps over the record's temporaries `t`.
Stringify(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1. Let stack be a new empty List. 2. Let indent be the empty String. 3. Let PropertyList and ReplacerFunction be
    // undefined.
    stack := array.NewArray(env, 0)
    if word.IsSentinel(stack) {
        return stack
    }
    t.Store(mut *env.vs, RecordStack, stack)
    var s := State(fp: fp, t: *t, replacer: false, depth: 0, out: array.NewRootedBuilder(t, RecordOut), members: 0)
    // 4. If replacer is an Object: a. If IsCallable(replacer), set ReplacerFunction to replacer. b. Else if IsArray:
    // the PropertyList.
    replacer := runtime.Arg(&*env, fp, 1)
    if word.IsObject(replacer) {
        if array.IsCallable(env, replacer) {
            s.replacer = true
        } else if array.IsArray(env, runtime.Arg(&*env, fp, 1)) {
            list := PropertyList(env, fp)
            if word.IsSentinel(list) {
                return list
            }
            t.Store(mut *env.vs, RecordList, list)
        }
    }
    // 5-8. The gap from space.
    gap := Gap(env, runtime.Arg(&*env, fp, 2))
    if word.IsSentinel(gap) {
        return gap
    }
    t.Store(mut *env.vs, RecordGap, gap)
    // 9. Let wrapper be OrdinaryObjectCreate(%Object.prototype%). 10. Perform ! CreateDataPropertyOrThrow(wrapper, "",
    // value). The wrapper is observable only as the replacer's `this`, so it is made only for a replacer. The empty
    // String is the interned `Names.empty`.
    if s.replacer {
        holder := runtime.OrdinaryCreateFromConstructor(env, word.Undefined, realm.IntrinsicId.ObjectProto)
        if word.IsSentinel(holder) {
            return holder
        }
        t.Store(mut *env.vs, RecordHolder, holder)
        r := runtime.GenericDefineKeyed(env, t.Load(&*env.vs, RecordHolder), word.EncodeStringUnchecked(env.names.empty), runtime.Arg(&*env, fp, 0))
        if word.IsSentinel(r) {
            return r
        }
    }
    // 11. Let state be the JSON Serialization Record. 12. Return ? SerializeJSONProperty(state, "", wrapper).
    lt := runtime.Reserve(env, fp, 0, SerCells) else {
        return word.Exc
    }
    defer runtime.Release(env, lt)
    lt.Store(mut *env.vs, SerKey, word.EncodeStringUnchecked(env.names.empty))
    lt.Store(mut *env.vs, SerValue, runtime.Arg(&*env, fp, 0))
    return Top(env, mut s, &lt)
}

/// SerializeJSONProperty(state, "", wrapper) over the top level's temporaries `lt`, then the output's String.
Top(env: mut runtime.Env, s: mut State, lt: &runtime.Temps): word.Value {
    v := Resolve(env, s, lt)
    if word.IsSentinel(v) {
        return v
    }
    if !Serializes(env, lt.Load(&*env.vs, SerValue)) {
        return word.Undefined
    }
    w := Emit(env, s, lt)
    if word.IsSentinel(w) {
        return w
    }
    return s.out.Finish(env)
}

/// PropertyList's temporaries: the list, and the item being added.
const ListOut: u64 = 0
const ListItem: u64 = 1
const ListCells: u64 = 2

/// 25.5.4 step 4.b: the PropertyList of the replacer array, argument 1 of the frame at `fp`: an array of unique
/// Strings, or a sentinel.
PropertyList(env: mut runtime.Env, fp: u64): word.Value {
    t := runtime.Reserve(env, fp, 0, ListCells) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    return PropertyListIn(env, fp, &t)
}

/// PropertyList's steps over its temporaries `t`.
PropertyListIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // i. Set PropertyList to a new empty List. ii. Let len be ? LengthOfArrayLike(replacer).
    list := array.NewArray(env, 0)
    if word.IsSentinel(list) {
        return list
    }
    t.Store(mut *env.vs, ListOut, list)
    len := array.LengthOf(env, runtime.Arg(&*env, fp, 1)) else {
        return word.Exc
    }
    var n: u32 = 0
    // iii. Let k be 0. iv. Repeat, while k < len:
    for k in 0..len {
        // 1-2. Let v be ? Get(replacer, ! ToString(𝔽(k))). 3. Let item be undefined.
        v := array.GetIndex(env, runtime.Arg(&*env, fp, 1), k)
        if word.IsSentinel(v) {
            return v
        }
        // 4. If v is a String, set item to v. 5. Else if v is a Number, set item to ! ToString(v). 6. Else if v is an
        // Object with [[StringData]] or [[NumberData]], set item to ? ToString(v).
        t.Store(mut *env.vs, ListItem, v)
        if !word.IsString(v) && !word.IsNumber(v) && !IsWrapper(env, t.Load(&*env.vs, ListItem), cell.InstanceStringWrapper) && !IsWrapper(env, t.Load(&*env.vs, ListItem), cell.InstanceNumberWrapper) {
            continue
        }
        item := runtime.ToString(env, t.Load(&*env.vs, ListItem))
        if word.IsSentinel(item) {
            return item
        }
        t.Store(mut *env.vs, ListItem, item)
        // 7. If item is not undefined and PropertyList does not contain item, append item to PropertyList.
        if !Listed(env, t, n) {
            r := array.StoreElement(env, word.RefIndex(t.Load(&*env.vs, ListOut)), n, t.Load(&*env.vs, ListItem))
            if word.IsSentinel(r) {
                return r
            }
            n += 1
        }
    }
    return t.Load(&*env.vs, ListOut)
}

/// True when the first `n` elements of the list in `t` hold the item in `t`.
Listed(env: mut runtime.Env, t: &runtime.Temps, n: u32): bool {
    for j in 0..n {
        e := array.GetIndex(env, t.Load(&*env.vs, ListOut), u64(j))
        if runtime.SameValueZero(env, e, t.Load(&*env.vs, ListItem)) == word.True {
            return true
        }
    }
    return false
}

/// 25.5.4 steps 5 to 8: the gap String from `space0` (undefined for no gap), or a sentinel.
Gap(env: mut runtime.Env, space0: word.Value): word.Value {
    var space := space0
    // 5. If space is an Object: a. With [[NumberData]], set space to ? ToNumber(space). b. With [[StringData]], set
    // space to ? ToString(space).
    if IsWrapper(env, space, cell.InstanceNumberWrapper) {
        space = runtime.ToNumber(env, space)
    } else if IsWrapper(env, space, cell.InstanceStringWrapper) {
        space = runtime.ToString(env, space)
    }
    if word.IsSentinel(space) {
        return space
    }
    // 6. If space is a Number: a. Let spaceMV be min(10, ! ToIntegerOrInfinity(space)). b. If spaceMV < 1, the gap
    // is the empty String; c. else spaceMV spaces.
    if word.IsNumber(space) {
        n := value.NumberValue(space)
        if !(n >= 1.0) {
            return word.Undefined
        }
        count := if n >= Cast[f64](MaxGap) { MaxGap } else { Cast[u64](n) }
        spaces := "          "
        return array.AtomString(env, spaces[0..Cast[int](count)])
    }
    // 7. Else if space is a String: the gap is its first 10 code units.
    if word.IsString(space) {
        units := u64(env.s.Cells().Units(word.RefIndex(space)))
        if units == 0 {
            return word.Undefined
        }
        if units <= MaxGap {
            return space
        }
        g := env.s.Substring(word.RefIndex(space), 0, MaxGap) else err {
            return array.StringFault(env, err)
        }
        return word.EncodeStringUnchecked(g)
    }
    // 8. Else, the gap is the empty String.
    return word.Undefined
}

/// True when `v` is an object of wrapper instance type `t`.
IsWrapper(env: mut runtime.Env, v: word.Value, t: u16): bool {
    return word.IsObject(v) && array.LookAt(env, word.RefIndex(v)).instance_type == t
}

// ECMA-262 25.5.4.2 SerializeJSONProperty (sec-serializejsonproperty), steps 1 to 4
/// The value SerializeJSONProperty serializes for the key in level `lt` of the current holder, after toJSON, the
/// replacer and a wrapper's primitive, also left in SerValue; or a sentinel.
Resolve(env: mut runtime.Env, s: mut State, lt: &runtime.Temps): word.Value {
    // 1. Let value be ? Get(holder, key) (the caller read it into SerValue).
    // 2. If value is an Object or a BigInt: a. Let toJSON be ? GetV(value, "toJSON"). b. If IsCallable(toJSON), set
    // value to ? Call(toJSON, value, « key »).
    value := lt.Load(&*env.vs, SerValue)
    if word.IsObject(value) || word.IsBigInt(value) {
        atom := array.Atom(env, "toJSON") else {
            return word.Exc
        }
        to_json := runtime.GenericGetNamed(env, lt.Load(&*env.vs, SerValue), atom)
        if word.IsSentinel(to_json) {
            return to_json
        }
        lt.Store(mut *env.vs, SerFn, to_json)
        if array.IsCallable(env, lt.Load(&*env.vs, SerFn)) {
            args := [lt.Load(&*env.vs, SerKey)]
            called := runtime.Call(env, lt.Load(&*env.vs, SerFn), lt.Load(&*env.vs, SerValue), args[..])
            if word.IsSentinel(called) {
                return called
            }
            lt.Store(mut *env.vs, SerValue, called)
        }
        lt.Store(mut *env.vs, SerFn, word.Undefined)
    }
    // 3. If state.[[ReplacerFunction]] is not undefined, set value to ? Call(ReplacerFunction, holder, « key, value »).
    if s.replacer {
        holder := s.Holder(env)
        args := [lt.Load(&*env.vs, SerKey), lt.Load(&*env.vs, SerValue)]
        replaced := runtime.Call(env, runtime.Arg(&*env, s.fp, 1), holder, args[..])
        if word.IsSentinel(replaced) {
            return replaced
        }
        lt.Store(mut *env.vs, SerValue, replaced)
    }
    // 4. If value is an Object: a. [[IsRawJSON]] (Emit writes its rawJSON). b. [[NumberData]]: ? ToNumber(value).
    // c. [[StringData]]: ? ToString(value). d. [[BooleanData]]: value.[[BooleanData]]. e. [[BigIntData]] (`[[BigIntData]]` wrapper).
    if !word.IsObject(lt.Load(&*env.vs, SerValue)) {
        return lt.Load(&*env.vs, SerValue)
    }
    sv_idx := word.RefIndex(lt.Load(&*env.vs, SerValue))
    t := array.LookAt(env, sv_idx).instance_type
    var prim := lt.Load(&*env.vs, SerValue)
    if t == cell.InstanceNumberWrapper {
        prim = runtime.ToNumber(env, lt.Load(&*env.vs, SerValue))
    } else if t == cell.InstanceStringWrapper {
        prim = runtime.ToString(env, lt.Load(&*env.vs, SerValue))
    } else if t == cell.InstanceBooleanWrapper {
        var h := runtime.HeapOf(mut *env.s)
        prim = h.LoadValue(word.RefIndex(lt.Load(&*env.vs, SerValue)), WrappedEnd, OffWrappedValue)
    }
    if !word.IsSentinel(prim) {
        lt.Store(mut *env.vs, SerValue, prim)
    }
    return prim
}

/// True when SerializeJSONProperty writes something for resolved `v` (steps 5 to 11: not undefined, a Symbol or a
/// callable object, which give undefined).
Serializes(env: mut runtime.Env, v: word.Value): bool {
    return !word.IsUndefined(v) && !word.IsSymbol(v) && !(word.IsObject(v) && array.IsCallable(env, v))
}

/// 25.5.4.2 steps 5 to 10 for the resolved value in SerValue of level `lt`, which Serializes: its JSON text, written
/// to the output.
Emit(env: mut runtime.Env, s: mut State, lt: &runtime.Temps): word.Value {
    v := lt.Load(&*env.vs, SerValue)
    // 5. If value is null, return "null". 6. If value is true, return "true". 7. If value is false, return "false".
    if word.IsNull(v) {
        return s.out.Ascii(env, "null")
    }
    if word.IsBoolean(v) {
        return s.out.Ascii(env, if v == word.True { "true" } else { "false" })
    }
    // 8. If value is a String, return QuoteJSONString(value).
    if word.IsString(v) {
        return Quote(mut s.out, env, lt, SerValue)
    }
    // 9. If value is a Number: a. If value is finite, return ! ToString(value). b. Return "null".
    if word.IsNumber(v) {
        n := value.NumberValue(v)
        if math.IsNan(n) || math.IsInf(n) {
            return s.out.Ascii(env, "null")
        }
        var buf: [num.NumberStringCap]u8 = [0; num.NumberStringCap]
        len := num.NumberToStringInto(mut buf, n)
        return s.out.Bytes(env, buf[0..len])
    }
    // 10. If value is a BigInt, throw a TypeError exception.
    if !word.IsObject(v) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Do not know how to serialize a BigInt")
    }
    // 4.a. A raw JSON object: its rawJSON String, as it is.
    if IsRawJson(env, v) {
        atom := RawJsonAtom(env)
        raw := runtime.GenericGetNamed(env, lt.Load(&*env.vs, SerValue), atom)
        return if word.IsString(raw) { s.out.Str(env, raw) } else { runtime.InternalIn(env) }
    }
    // 11. If value is an Object and IsCallable(value) is false: a. If IsArray, SerializeJSONArray. b. Else,
    // SerializeJSONObject.
    return Nested(env, s, lt)
}

/// The shared opening of SerializeJSONObject and SerializeJSONArray (steps 1 to 4) for the object in SerValue of `lt`:
/// Native stack check, cycle check, the push onto the stack and the deeper indent; then the body over a fresh level;
/// then steps 11 and 12 (pop, indent back).
Nested(env: mut runtime.Env, s: mut State, lt: &runtime.Temps): word.Value {
    room := StackRoom(env)
    if word.IsSentinel(room) {
        return room
    }
    if s.depth >= MaxNesting {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Maximum call stack size exceeded")
    }
    // 1. If state.[[Stack]] contains value, throw a TypeError exception because the structure is cyclical.
    if OnStack(env, &*s, lt.Load(&*env.vs, SerValue)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Converting circular structure to JSON")
    }
    // 2. Append value to state.[[Stack]]. 3. Let stepback be state.[[Indent]]. 4. Set state.[[Indent]] to the
    // string-concatenation of stepback and state.[[Gap]].
    pushed := array.StoreElement(env, word.RefIndex(s.Stack(&*env)), Trunc[u32](s.depth), lt.Load(&*env.vs, SerValue))
    if word.IsSentinel(pushed) {
        return pushed
    }
    s.depth += 1
    r := NestedLevel(env, s)
    // 11. Remove the last element of state.[[Stack]]. 12. Set state.[[Indent]] to stepback.
    s.depth -= 1
    return r
}

/// Nested's body (SerializeJSONArray or SerializeJSONObject) over a fresh level's temporaries, for the object on top
/// of the stack.
NestedLevel(env: mut runtime.Env, s: mut State): word.Value {
    inner := runtime.Reserve(env, s.fp, 0, SerCells) else {
        return word.Exc
    }
    defer runtime.Release(env, inner)
    top := s.Holder(env)
    return if array.IsArray(env, top) { SerializeArray(env, s, &inner) } else { SerializeObject(env, s, &inner) }
}

/// True when object `v` is on the serialization stack: one scan of the stack array's store (a fresh array of a
/// lattice kind, which only this serialization writes). Nothing here allocates.
OnStack(env: mut runtime.Env, s: &State, v: word.Value): bool {
    v_r := PushJsonRoot(env.root_scope, v)
    defer v_r.Pop()
    var h := runtime.HeapOf(mut *env.s)
    stack := word.RefIndex(s.t.Load(&*env.vs, RecordStack))
    sv := elements.ReadStore(&h, stack)
    target := v_r.Get()
    for i in 0..Trunc[u32](s.depth) {
        if (elements.ReadSlot(&h, &sv, sv.start +% i) else { word.Undefined }) == target {
            return true
        }
    }
    return false
}

/// Writes the separator before a member or element: "," after the first, then, with a gap, a newline and the indent.
Separator(env: mut runtime.Env, s: mut State, first: bool): word.Value {
    if !first {
        r := s.out.Ascii(env, ",")
        if word.IsSentinel(r) {
            return r
        }
    }
    if word.IsUndefined(s.Gap(&*env)) {
        return word.True
    }
    return Indent(env, s, s.depth)
}

/// A newline and `depth` copies of the gap.
Indent(env: mut runtime.Env, s: mut State, depth: u64): word.Value {
    r := s.out.Ascii(env, "\n")
    if word.IsSentinel(r) {
        return r
    }
    for _ in 0..depth {
        g := s.out.Str(env, s.Gap(&*env))
        if word.IsSentinel(g) {
            return g
        }
    }
    return word.True
}

/// The close of a non-empty member list with a gap: a newline and the stepback indent (steps 10.b and 10.c).
Close(env: mut runtime.Env, s: mut State, any: bool, bracket: str): word.Value {
    if any && !word.IsUndefined(s.Gap(&*env)) {
        r := Indent(env, s, s.depth -% 1)
        if word.IsSentinel(r) {
            return r
        }
    }
    return s.out.Ascii(env, bracket)
}

// ECMA-262 25.5.4.5 SerializeJSONObject (sec-serializejsonobject), steps 5 to 10
/// Writes the members of the object on top of the stack, over level `lt`.
SerializeObject(env: mut runtime.Env, s: mut State, lt: &runtime.Temps): word.Value {
    // 5. If state.[[PropertyList]] is not undefined, let K be it. 6. Else, let K be ? EnumerableOwnProperties(value,
    // key).
    var keys := s.t.Load(&*env.vs, RecordList)
    if word.IsUndefined(keys) {
        top := s.Holder(env)
        keys = EnumerableKeys(env, s.fp, top)
    }
    if word.IsSentinel(keys) {
        return keys
    }
    lt.Store(mut *env.vs, SerKeys, keys)
    open := s.out.Ascii(env, "{")
    if word.IsSentinel(open) {
        return open
    }
    // 7. Let partial be a new empty List. 8. For each element P of K:
    var any := false
    n := u64(array.ArrayLen(env, word.RefIndex(lt.Load(&*env.vs, SerKeys))))
    for i in 0..n {
        s.members += 1
        p := array.Poll(env, s.members)
        if word.IsSentinel(p) {
            return p
        }
        lt.Store(mut *env.vs, SerKey, array.GetIndex(env, lt.Load(&*env.vs, SerKeys), i))
        // a. Let strP be ? SerializeJSONProperty(state, P, value).
        top := s.Holder(env)
        got := runtime.GenericGetKeyed(env, top, lt.Load(&*env.vs, SerKey))
        if word.IsSentinel(got) {
            return got
        }
        lt.Store(mut *env.vs, SerValue, got)
        r := Resolve(env, s, lt)
        if word.IsSentinel(r) {
            return r
        }
        // b. If strP is not undefined: i. Let member be QuoteJSONString(P). ii. Append ":". iii. With a gap, append
        // a space. iv. Append strP. v. Append member to partial.
        if !Serializes(env, lt.Load(&*env.vs, SerValue)) {
            continue
        }
        w := Member(env, s, !any, lt)
        if word.IsSentinel(w) {
            return w
        }
        any = true
    }
    // 9. If partial is empty, let final be "{}". 10. Else: the members joined by "," (a. no gap) or by ",\n" and the
    // indent, between "{\n" and the stepback indent then "}" (b. a gap).
    return Close(env, s, any, "}")
}

/// One member of an object: the separator, the quoted key, ":" (and a space with a gap), then the value, from `lt`.
Member(env: mut runtime.Env, s: mut State, first: bool, lt: &runtime.Temps): word.Value {
    sep := Separator(env, s, first)
    if word.IsSentinel(sep) {
        return sep
    }
    q := Quote(mut s.out, env, lt, SerKey)
    if word.IsSentinel(q) {
        return q
    }
    colon := s.out.Ascii(env, if word.IsUndefined(s.Gap(&*env)) { ":" } else { ": " })
    if word.IsSentinel(colon) {
        return colon
    }
    return Emit(env, s, lt)
}

// ECMA-262 25.5.4.6 SerializeJSONArray (sec-serializejsonarray), steps 5 to 10
/// Writes the elements of the array on top of the stack over level `lt`, `null` for each that does not serialize.
SerializeArray(env: mut runtime.Env, s: mut State, lt: &runtime.Temps): word.Value {
    // 5. Let partial be a new empty List. 6. Let len be ? LengthOfArrayLike(value).
    top := s.Holder(env)
    len := array.LengthOf(env, top) else {
        return word.Exc
    }
    open := s.out.Ascii(env, "[")
    if word.IsSentinel(open) {
        return open
    }
    // 7. Let index be 0. 8. Repeat, while index < len:
    for k in 0..len {
        s.members += 1
        p := array.Poll(env, s.members)
        if word.IsSentinel(p) {
            return p
        }
        sep := Separator(env, s, k == 0)
        if word.IsSentinel(sep) {
            return sep
        }
        // a. Let strP be ? SerializeJSONProperty(state, ! ToString(𝔽(index)), value).
        holder := s.Holder(env)
        got := array.GetIndex(env, holder, k)
        if word.IsSentinel(got) {
            return got
        }
        lt.Store(mut *env.vs, SerValue, got)
        if word.IsObject(got) || s.replacer {
            key := IndexKeyString(env, k)
            if word.IsSentinel(key) {
                return key
            }
            lt.Store(mut *env.vs, SerKey, key)
            r := Resolve(env, s, lt)
            if word.IsSentinel(r) {
                return r
            }
        }
        // b. If strP is undefined, append "null" to partial. c. Else, append strP to partial.
        e := if Serializes(env, lt.Load(&*env.vs, SerValue)) { Emit(env, s, lt) } else { s.out.Ascii(env, "null") }
        if word.IsSentinel(e) {
            return e
        }
    }
    // 9. If partial is empty, let final be "[]". 10. Else: joined as SerializeJSONObject's members.
    return Close(env, s, len > 0, "]")
}

/// The String key of index `k` (below 2^53).
IndexKeyString(env: mut runtime.Env, k: u64): word.Value {
    if k <= 0xFFFF_FFFE {
        return IndexString(env, Trunc[u32](k))
    }
    return runtime.ToString(env, array.Num(k))
}
