// Why: JSON.stringify must honor observable property access, toJSON, replacers and cycles.
// What: JsonStringify and the ECMA-262 25.5.4 serialization record and traversal.
// How: Try a non-observable fast traversal before falling back to rooted per-level temporaries.

import builtins.array
import oct_heap.cage
import oct_heap.word
import oct_object.cell
import oct_object.elements
import oct_object.realm
import oct_object.value
import runtime

// Slow-path serialization values live in temporaries of JSON.stringify's frame ([[Stack]],
// [[Gap]], [[PropertyList]], and wrapper in one run, and each slow nesting level's key list, key, value, and toJSON
// in a run of its own). The output buffer lives off the GC heap and needs no VM-stack chunk rooting.

/// Byte offset of a Boolean, Number or String wrapper's one internal word, its primitive (O9; `runtime`'s
/// OffWrappedValue, which is private).
const OffWrappedValue: u64 = 16

/// Bytes of a wrapper cell up to the end of that word.
const WrappedEnd: u64 = 24

/// The most code units of the gap (25.5.4 steps 6 and 7: at most 10).
const MaxGap: u64 = 10

/// The deepest nesting stringify serializes; deeper is a RangeError, as a stack overflow would be (CT1.8). It bounds
/// the cycle check's linear scans of the stack (step 1) to O(MaxNesting^2) in the worst case.
const MaxNesting: u64 = 10000

/// Cap on fast-path subtree rollbacks during a single slow-path `JSON.stringify` call, guaranteeing strict O(N) worst
/// case even on deeply nested non-plain structures.
const MaxFastBails: u32 = 8

/// The record's temporaries: [[Stack]] (an array, allocated lazily on slow path), [[Gap]] (undefined for none),
/// [[PropertyList]] (undefined for none), and the wrapper (undefined without a replacer).
const RecordStack: u64 = 0
const RecordGap: u64 = 1
const RecordList: u64 = 2
const RecordHolder: u64 = 3
const RecordCells: u64 = 4

/// A nesting level's temporaries: the key list (an object's), the current key, the value being serialized (Resolve's
/// result replaces the value read), and a `toJSON` method while it is called.
const SerKeys: u64 = 0
const SerKey: u64 = 1
const SerValue: u64 = 2
const SerFn: u64 = 3
const SerCells: u64 = 4

// ECMA-262 25.5.4.1 JSON Serialization Record (sec-json-serialization-record)
/// The serialization's state: the native frame at `fp` (argument 1 is [[ReplacerFunction]] when `replacer`), the
/// record's temporaries `t`, the off-heap output `JsonBuf`, cached `"toJSON"` atom / prototype cleanliness, and
/// cycle-stack depth.
view struct State {
    fp: u64
    t: runtime.Temps
    replacer: bool
    has_list: bool
    depth: u64
    out: mut JsonBuf
    protos: FastProtos
    protos_dirty: bool
    fast_bails: u32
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

/// Smart initial `JsonBuf` capacity clamped to `[512, 1 << 20]`, blending top-level container/string size hints
/// (for cold first calls) with the agent-local output-length EMA (+12.5% headroom for zero-realloc warmed calls).
EstimateStringifyCap(env: &runtime.Env, v: word.Value): int {
    var est := Cast[u64](InlineOutputBytes)
    hi := Trunc[u32](v >> 32)
    ref_idx := Trunc[u32](v)
    if hi == word.HiString {
        s_est := u64(env.s.Cells().ByteLen(ref_idx)) +% 16
        if s_est > est {
            est = s_est
        }
    } else if hi == word.HiObject {
        // Repeated small responses can skip the shape lookup. A larger next value still grows normally.
        ema := u64(env.jobs.json_stringify_cache.ema_out_len)
        ema_est := ema +% (ema >> 3)
        if ema != 0 && ema_est <= est {
            return InlineOutputBytes
        }
        c := env.s.c
        bt := &*env.s.bt
        if r0 := bt.ReadCell(c, ref_idx, cage.ObjectHeaderBytes) {
            sid := r0.U32(0)
            rec := env.ss.GetShape(sid)
            if rec.instance_type == cell.InstanceArray {
                if ar := r0.Resize(24) {
                    arr_len := u64(ReadArrayLenWord(ar.Value(elements.OffArrayLength)))
                    kind := ar.U8(cage.OffAux8) & cage.KindMask
                    per_elem: u64 = if kind == elements.KindPackedRef32 { 160 } else { 16 }
                    s_est := if arr_len > 65536 { u64(1 << 20) } else { arr_len *% per_elem +% 16 }
                    if s_est > est {
                        est = s_est
                    }
                }
            } else if rec.instance_type == cell.InstanceOrdinary {
                s_est := u64(rec.prop_count) *% 24 +% 16
                if s_est > est {
                    est = s_est
                }
                if ema == 0 && rec.inline_cap > 0 {
                    var probe_n := Cast[int](rec.prop_count)
                    if Cast[int](rec.inline_cap) < probe_n {
                        probe_n = Cast[int](rec.inline_cap)
                    }
                    if probe_n > 4 {
                        probe_n = 4
                    }
                    if full_r := r0.Resize(cell.ObjectCellSize(u32(rec.internal_words), u32(rec.inline_cap))) {
                        var nested_est := s_est
                        for si in 0..probe_n {
                            sv := full_r.Value(cell.InlineSlotOffset(u32(rec.internal_words), Cast[u32](si)))
                            shi := Trunc[u32](sv >> 32)
                            sidx := Trunc[u32](sv)
                            if shi == word.HiString {
                                nested_est +%= u64(env.s.Cells().ByteLen(sidx)) +% 16
                            } else if shi == word.HiObject {
                                if sr0 := bt.ReadCell(c, sidx, cage.ObjectHeaderBytes) {
                                    srec := env.ss.GetShape(sr0.U32(0))
                                    if srec.instance_type == cell.InstanceArray {
                                        if sar := sr0.Resize(24) {
                                            alen := u64(ReadArrayLenWord(sar.Value(elements.OffArrayLength)))
                                            akind := sar.U8(cage.OffAux8) & cage.KindMask
                                            aper: u64 = if akind == elements.KindPackedRef32 { 160 } else { 16 }
                                            nested_est +%= if alen > 65536 { u64(1 << 20) } else { alen *% aper +% 16 }
                                        }
                                    }
                                }
                            }
                        }
                        if nested_est > est {
                            est = nested_est
                        }
                    }
                }
            }
        }
        if ema_est > est {
            est = ema_est
        }
    }
    if est > u64(1 << 20) {
        return 1 << 20
    }
    return Cast[int](est)
}

/// Runs `FastSerializeTop` with disjoint borrows of `FastReadCtx` and `env.jobs.json_stringify_cache`.
RunFastTop(
    env: mut runtime.Env,
    aux: &Arena,
    out: mut JsonBuf,
    protos: &FastProtos,
    gap_w: word.Value,
    val0: word.Value,
): (loaded: bool, outcome: FastOutcome) {
    use_persist := env.jobs.json_stringify_cache.Prepare(
        env.realm.Id(),
        env.realm.Subspace(),
        protos.obj_proto_obj,
        env.cycle.PublicShapeEpoch(),
    )
    var rc := FastReadCtx(c: env.s.c, bt: &*env.s.bt, agent_cx: &*env.s.agent_cx, ss: env.ss, pk: env.pk)
    if use_persist {
        protos.Remember(mut env.jobs.json_stringify_cache)
    }
    var fast := NewFastState(aux, *protos, mut env.jobs.json_stringify_cache, use_persist, 0, 0)
    if !fast.LoadGap(rc.Cells(), gap_w) {
        return (loaded: false, outcome: FastOutcome.Bail)
    }
    outcome := FastSerializeTop(&rc, out, mut fast, val0)
    return (loaded: true, outcome: outcome)
}

/// JSON.stringify's steps over the record's temporaries `t`.
Stringify(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // One temporary arena covers output growth and fast traversal spills.
    var out_sc := env.scratch.Sub() else {
        return runtime.InternalIn(env)
    }
    defer out_sc.Free()
    // 4. If replacer is an Object: a. If IsCallable(replacer), set ReplacerFunction to replacer. b. Else if IsArray:
    // the PropertyList.
    var has_replacer := false
    var has_list := false
    replacer := runtime.Arg(&*env, fp, 1)
    if word.IsObject(replacer) {
        if array.IsCallable(env, replacer) {
            has_replacer = true
        } else {
            is_array := array.IsArrayStatus(env, runtime.Arg(&*env, fp, 1))
            if word.IsSentinel(is_array) {
                return is_array
            }
            if is_array == word.True {
                list := PropertyList(env, fp)
                if word.IsSentinel(list) {
                    return list
                }
                t.Store(mut *env.vs, RecordList, list)
                has_list = true
            }
        }
    }
    // 5-8. The gap from space.
    space := runtime.Arg(&*env, fp, 2)
    gap := if space == word.Undefined { word.Undefined } else { Gap(env, space) }
    if word.IsSentinel(gap) {
        return gap
    }
    t.Store(mut *env.vs, RecordGap, gap)
    protos := CheckProtosClean(&*env)
    val0 := runtime.Arg(&*env, fp, 0)
    init_cap := EstimateStringifyCap(&*env, val0)
    var inline_buf: [InlineOutputBytes]u8 = [0; InlineOutputBytes]
    var out := NewOutputBuf(&out_sc, mut inline_buf, init_cap)
    // Fast path: no replacer function and no PropertyList -> zero-allocation traversal straight into `JsonBuf`.
    if !has_replacer && !has_list {
        gap_w := t.Load(&*env.vs, RecordGap)
        run := RunFastTop(env, &out_sc, mut out, &protos, gap_w, val0)
        if run.loaded {
            if run.outcome == FastOutcome.Ok {
                env.jobs.json_stringify_cache.RecordOutLen(out.Len())
                return out.Finish(env)
            }
            if run.outcome == FastOutcome.Omitted {
                return word.Undefined
            }
            if run.outcome == FastOutcome.Circular {
                return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Converting circular structure to JSON")
            }
            if run.outcome == FastOutcome.RangeError {
                return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Maximum call stack size exceeded")
            }
            if run.outcome == FastOutcome.Term {
                return word.Term
            }
            if run.outcome == FastOutcome.Oom {
                return runtime.InternalIn(env)
            }
            // FastOutcome.Bail: fall through to the full spec path with a clean `JsonBuf`.
            out.Clear()
            out.ascii = true
            return StringifySlow(env, fp, t, has_replacer, has_list, mut out, protos, 1)
        }
        return StringifySlow(env, fp, t, has_replacer, has_list, mut out, protos, MaxFastBails)
    }
    return StringifySlow(env, fp, t, has_replacer, has_list, mut out, protos, 0)
}

/// Full specification path of `JSON.stringify` (steps 1, 9-12) serializing into `out: mut JsonBuf`.
/// Returns `word.True` when serialized into `out`, `word.Undefined` when omitted, or `word.Exc`/`word.Term`.
/// When `val_from_arg0` is true, the top-level value is read from `runtime.Arg(fp, 0)`; otherwise it is loaded
/// from `t[RecordHolder]` (which is unused when `!has_replacer`), keeping the value GC-rooted across `NewArray`.
StringifySlowInto(
    env: mut runtime.Env,
    fp: u64,
    t: &runtime.Temps,
    has_replacer: bool,
    has_list: bool,
    out: mut JsonBuf,
    protos: FastProtos,
    initial_bails: u32,
    val_from_arg0: bool,
): word.Value {
    stack := array.NewArray(env, 0)
    if word.IsSentinel(stack) {
        return stack
    }
    t.Store(mut *env.vs, RecordStack, stack)
    var s := State(
        fp: fp,
        t: *t,
        replacer: has_replacer,
        has_list: has_list,
        depth: 0,
        out: mut *out,
        protos: protos,
        protos_dirty: false,
        fast_bails: initial_bails,
        members: 0,
    )
    // 9. Let wrapper be OrdinaryObjectCreate(%Object.prototype%). 10. Perform ! CreateDataPropertyOrThrow(wrapper, "",
    // value). The wrapper is observable only as the replacer's `this`, so it is made only for a replacer.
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
    top_val := if val_from_arg0 { runtime.Arg(&*env, fp, 0) } else { t.Load(&*env.vs, RecordHolder) }
    lt.Store(mut *env.vs, SerKey, word.EncodeStringUnchecked(env.names.empty))
    lt.Store(mut *env.vs, SerValue, top_val)
    return TopInto(env, mut s, &lt)
}

/// Full specification path of `JSON.stringify` (steps 1, 9-12) finishing `out` as a JS String.
StringifySlow(
    env: mut runtime.Env,
    fp: u64,
    t: &runtime.Temps,
    has_replacer: bool,
    has_list: bool,
    out: mut JsonBuf,
    protos: FastProtos,
    initial_bails: u32,
): word.Value {
    r := StringifySlowInto(env, fp, t, has_replacer, has_list, out, protos, initial_bails, true)
    if r != word.True {
        return r
    }
    return out.Finish(env)
}

/// SerializeJSONProperty(state, "", wrapper) over the top level's temporaries `lt`, leaving UTF-8 bytes in `s.out`.
TopInto(env: mut runtime.Env, s: mut State, lt: &runtime.Temps): word.Value {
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
    env.jobs.json_stringify_cache.RecordOutLen(s.out.Len())
    return word.True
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
    var scratch := env.scratch.Sub() else {
        return runtime.InternalIn(env)
    }
    defer scratch.Free()
    small_list := len <= LinearListLimit
    var heads := Map[u32, u32].New(&scratch)
    var links := List[u32].New(&scratch)
    var n: u32 = 0
    // iii. Let k be 0. iv. Repeat, while k < len:
    for k in 0..len {
        poll := array.Poll(env, k)
        if word.IsSentinel(poll) {
            return poll
        }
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
        seen := if small_list {
            Listed(env, t, n)
        } else {
            info := env.s.HashOf(word.RefIndex(t.Load(&*env.vs, ListItem))) else {
                return runtime.InternalIn(env)
            }
            IndexedListed(env, t, info.Key(env.s.secret), mut heads, mut links)
        }
        if word.IsSentinel(seen) {
            return seen
        }
        if seen == word.False {
            r := array.StoreElement(env, word.RefIndex(t.Load(&*env.vs, ListOut)), n, t.Load(&*env.vs, ListItem))
            if word.IsSentinel(r) {
                return r
            }
            n += 1
        }
    }
    return t.Load(&*env.vs, ListOut)
}

/// Bound the cost of allocation-free linear scans on short replacer lists.
const LinearListLimit: u64 = 16

/// True when the first `n` elements of the list in `t` hold the item in `t`, or an exception.
Listed(env: mut runtime.Env, t: &runtime.Temps, n: u32): word.Value {
    for j in 0..n {
        equal := ListedAt(env, t, j)
        if equal != word.False {
            return equal
        }
    }
    return word.False
}

/// Compare only rooted strings. A previous lookup or hashing a rope may have triggered collection.
ListedAt(env: mut runtime.Env, t: &runtime.Temps, index: u32): word.Value {
    e := array.GetIndex(env, t.Load(&*env.vs, ListOut), u64(index))
    if word.IsSentinel(e) {
        return e
    }
    return runtime.SameValueZero(env, e, t.Load(&*env.vs, ListItem))
}

/// ECMA-262 25.5.4 step 4.b.iv.7. The index contains only one-based positions in the rooted list.
/// Keep distinct strings with equal hashes chained and test equality before suppressing an entry.
/// Grow with the number of unique strings, independent of a proxy's reported length.
IndexedListed(env: mut runtime.Env, t: &runtime.Temps, hash: u32, heads: mut Map[u32, u32], links: mut List[u32]): word.Value {
    head := if entry := heads.Get(&hash) { *entry } else { u32(0) }
    var pos := head
    for pos != 0 {
        index := pos - 1
        equal := ListedAt(env, t, index)
        if equal != word.False {
            return equal
        }
        pos = links.Items()[Cast[int](index)]
    }
    links.Push(head) else {
        return runtime.InternalIn(env)
    }
    heads.Set(hash, Cast[u32](links.Len())) else {
        return runtime.InternalIn(env)
    }
    return word.False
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
    val := lt.Load(&*env.vs, SerValue)
    if word.IsObject(val) || word.IsBigInt(val) {
        to_json := runtime.GenericGetNamed(env, lt.Load(&*env.vs, SerValue), s.protos.to_json_atom)
        s.protos_dirty = true
        if word.IsSentinel(to_json) {
            return to_json
        }
        lt.Store(mut *env.vs, SerFn, to_json)
        if array.IsCallable(env, lt.Load(&*env.vs, SerFn)) {
            args := [lt.Load(&*env.vs, SerKey)]
            called := runtime.Call(env, lt.Load(&*env.vs, SerFn), lt.Load(&*env.vs, SerValue), &args)
            s.protos_dirty = true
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
        replaced := runtime.Call(env, runtime.Arg(&*env, s.fp, 1), holder, &args)
        s.protos_dirty = true
        if word.IsSentinel(replaced) {
            return replaced
        }
        lt.Store(mut *env.vs, SerValue, replaced)
    }
    // 4. If value is an Object: a. [[IsRawJSON]] (Emit writes its rawJSON). b. [[NumberData]]: ? ToNumber(value).
    // c. [[StringData]]: ? ToString(value). d. [[BooleanData]]: value.[[BooleanData]]. e. [[BigIntData]]: unbox without coercion.
    if !word.IsObject(lt.Load(&*env.vs, SerValue)) {
        return lt.Load(&*env.vs, SerValue)
    }
    sv_idx := word.RefIndex(lt.Load(&*env.vs, SerValue))
    t := array.LookAt(env, sv_idx).instance_type
    var prim := lt.Load(&*env.vs, SerValue)
    if t == cell.InstanceNumberWrapper {
        prim = runtime.ToNumber(env, lt.Load(&*env.vs, SerValue))
        s.protos_dirty = true
    } else if t == cell.InstanceStringWrapper {
        prim = runtime.ToString(env, lt.Load(&*env.vs, SerValue))
        s.protos_dirty = true
    } else if t == cell.InstanceBooleanWrapper || t == cell.InstanceBigIntWrapper {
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

/// Appends ASCII text to `s.out`, converting `OutOfMemory` to an internal error sentinel.
OutAscii(env: mut runtime.Env, s: mut State, text: str): word.Value {
    s.out.AppendAscii(text) else {
        return runtime.InternalIn(env)
    }
    return word.True
}

/// 25.5.4.2 steps 5 to 10 for the resolved value in SerValue of level `lt`, which Serializes: its JSON text, written
/// to the output.
Emit(env: mut runtime.Env, s: mut State, lt: &runtime.Temps): word.Value {
    v := lt.Load(&*env.vs, SerValue)
    // 5. If value is null, return "null". 6. If value is true, return "true". 7. If value is false, return "false".
    if word.IsNull(v) {
        return OutAscii(env, s, "null")
    }
    if word.IsBoolean(v) {
        return OutAscii(env, s, if v == word.True { "true" } else { "false" })
    }
    // 8. If value is a String, return QuoteJSONString(value).
    if word.IsString(v) {
        QuoteString(mut *s.out, env.s.Cells(), word.RefIndex(v)) else {
            return runtime.InternalIn(env)
        }
        return word.True
    }
    // 9. If value is a Number: a. If value is finite, return ! ToString(value). b. Return "null".
    if word.IsInt32(v) {
        s.out.AppendInt32(word.UnboxInt32(v)) else {
            return runtime.InternalIn(env)
        }
        return word.True
    }
    if word.IsDouble(v) {
        s.out.AppendDouble(word.UnboxDouble(v)) else {
            return runtime.InternalIn(env)
        }
        return word.True
    }
    // 10. If value is a BigInt, throw a TypeError exception.
    if !word.IsObject(v) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Do not know how to serialize a BigInt")
    }
    // 4.a. A raw JSON object: its rawJSON String, as it is.
    if IsRawJson(env, v) {
        atom := RawJsonAtom(env)
        raw := runtime.GenericGetNamed(env, lt.Load(&*env.vs, SerValue), atom)
        if !word.IsString(raw) {
            return runtime.InternalIn(env)
        }
        s.out.AppendRawString(env.s.Cells(), word.RefIndex(raw)) else {
            return runtime.InternalIn(env)
        }
        return word.True
    }
    // 11. If value is an Object and IsCallable(value) is false: a. If IsArray, SerializeJSONArray. b. Else,
    // SerializeJSONObject.
    return Nested(env, s, lt)
}

/// Runs fast subtree serialization with disjoint borrows of `FastReadCtx` and `env.jobs.json_stringify_cache`.
RunFastSubtree(
    env: mut runtime.Env,
    aux: &Arena,
    s: mut State,
    gap_w: word.Value,
    stack_w: word.Value,
    obj_idx: u32,
): (ran: bool, outcome: FastOutcome, members: u64) {
    use_persist := env.jobs.json_stringify_cache.Prepare(
        env.realm.Id(),
        env.realm.Subspace(),
        s.protos.obj_proto_obj,
        env.cycle.PublicShapeEpoch(),
    )
    var rc := FastReadCtx(c: env.s.c, bt: &*env.s.bt, agent_cx: &*env.s.agent_cx, ss: env.ss, pk: env.pk)
    var fast := NewFastState(aux, s.protos, mut env.jobs.json_stringify_cache, use_persist, s.depth, s.members)
    // Populate ancestor objects from RecordStack so cycles back into slow ancestors are caught.
    if word.IsObject(stack_w) && s.depth > 0 {
        st_idx := word.RefIndex(stack_w)
        oh := rc.bt.ReadCell(rc.c, st_idx, cage.ObjectHeaderBytes) else {
            return (ran: false, outcome: FastOutcome.Bail, members: s.members)
        }
        skind := oh.U8(cage.OffAux8) & cage.KindMask
        sel := oh.U32(cage.OffElements)
        if !elements.IsLatticeKind(skind) || sel == 0 {
            return (ran: false, outcome: FastOutcome.Bail, members: s.members)
        }
        sh := rc.bt.ReadCell(rc.c, sel, elements.StoreHeaderBytes) else {
            return (ran: false, outcome: FastOutcome.Bail, members: s.members)
        }
        scap := sh.U32(elements.OffStoreCapacity)
        sstart := sh.U32(elements.OffStoreStart)
        sr := sh.Resize(elements.LatticeStoreBytes(skind, scap)) else {
            return (ran: false, outcome: FastOutcome.Bail, members: s.members)
        }
        for i in 0..Trunc[u32](s.depth) {
            if anc := ReadLatticeSlotFast(&sr, skind, scap, sstart +% i) {
                if word.IsObject(anc) {
                    fast.PushCycle(word.RefIndex(anc)) else {
                        return (ran: false, outcome: FastOutcome.Bail, members: s.members)
                    }
                }
            }
        }
    }
    if !fast.LoadGap(rc.Cells(), gap_w) {
        return (ran: false, outcome: FastOutcome.Bail, members: s.members)
    }
    outcome := FastSerializeObjOrArr(&rc, mut *s.out, mut fast, obj_idx)
    return (ran: true, outcome: outcome, members: fast.members)
}

/// Attempts fast-path serialization of an already-resolved subtree `v` from the slow path (bounded by `MaxFastBails` so
/// rollback stays O(N) even on pathological deep trees). Returns `some(result)` if handled, `none` to continue slow.
TryFastSubtree(env: mut runtime.Env, s: mut State, v: word.Value): ?word.Value {
    if s.replacer || s.has_list || s.fast_bails >= MaxFastBails {
        return none
    }
    if s.protos_dirty {
        s.protos = CheckProtosClean(&*env)
        s.protos_dirty = false
    }
    var aux_sc := env.scratch.Sub() else {
        return none
    }
    defer aux_sc.Free()
    saved_len := s.out.Len()
    saved_ascii := s.out.ascii
    saved_members := s.members
    gap_w := s.Gap(&*env)
    stack_w := s.Stack(&*env)
    run := RunFastSubtree(env, &aux_sc, s, gap_w, stack_w, word.RefIndex(v))
    if !run.ran {
        return none
    }
    if run.outcome == FastOutcome.Ok {
        s.members = run.members
        return some(word.True)
    }
    if run.outcome == FastOutcome.Circular {
        return some(runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Converting circular structure to JSON"))
    }
    if run.outcome == FastOutcome.RangeError {
        return some(runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Maximum call stack size exceeded"))
    }
    if run.outcome == FastOutcome.Term {
        return some(word.Term)
    }
    if run.outcome == FastOutcome.Oom {
        return some(runtime.InternalIn(env))
    }
    // Roll back partial bytes from this subtree and count the bail.
    s.out.Truncate(saved_len)
    s.out.ascii = saved_ascii
    s.members = saved_members
    s.fast_bails += 1
    return none
}

/// The shared opening of SerializeJSONObject and SerializeJSONArray (steps 1 to 4) for the object in SerValue of `lt`:
/// CT1.8's check, the cycle check, the push onto the stack and the deeper indent; then the body over a fresh level;
/// then steps 11 and 12 (pop, indent back).
Nested(env: mut runtime.Env, s: mut State, lt: &runtime.Temps): word.Value {
    if done := TryFastSubtree(env, s, lt.Load(&*env.vs, SerValue)) {
        return done
    }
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
    is_array := array.IsArrayStatus(env, top)
    if word.IsSentinel(is_array) {
        return is_array
    }
    return if is_array == word.True { SerializeArray(env, s, &inner) } else { SerializeObject(env, s, &inner) }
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
        s.out.PushByte(0x2C) else {
            return runtime.InternalIn(env)
        }
    }
    if word.IsUndefined(s.Gap(&*env)) {
        return word.True
    }
    return Indent(env, s, s.depth)
}

/// A newline and `depth` copies of the gap (re-reads `RecordGap` from VM stack so moving-GC / `GapMoves` works).
Indent(env: mut runtime.Env, s: mut State, depth: u64): word.Value {
    s.out.PushByte(0x0A) else {
        return runtime.InternalIn(env)
    }
    gap_w := s.Gap(&*env)
    if !word.IsString(gap_w) {
        return word.True
    }
    cl := env.s.Cells()
    gap_idx := word.RefIndex(gap_w)
    for _ in 0..depth {
        s.out.AppendRawString(cl, gap_idx) else {
            return runtime.InternalIn(env)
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
    return OutAscii(env, s, bracket)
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
        s.protos_dirty = true
    }
    if word.IsSentinel(keys) {
        return keys
    }
    lt.Store(mut *env.vs, SerKeys, keys)
    open := OutAscii(env, s, "{")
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
        s.protos_dirty = true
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
    has_gap := !word.IsUndefined(s.Gap(&*env))
    QuoteKeyColon(mut *s.out, env.s.Cells(), word.RefIndex(lt.Load(&*env.vs, SerKey)), has_gap) else {
        return runtime.InternalIn(env)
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
    s.protos_dirty = true
    open := OutAscii(env, s, "[")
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
        s.protos_dirty = true
        if word.IsSentinel(got) {
            return got
        }
        lt.Store(mut *env.vs, SerValue, got)
        var need_resolve := s.replacer
        if !need_resolve && (word.IsObject(got) || word.IsBigInt(got)) {
            if s.protos_dirty {
                s.protos = CheckProtosClean(&*env)
                s.protos_dirty = false
            }
            need_resolve = !FastHasNoToJson(&*env, &s.protos, got)
        }
        if need_resolve {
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
        e := if Serializes(env, lt.Load(&*env.vs, SerValue)) { Emit(env, s, lt) } else { OutAscii(env, s, "null") }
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
