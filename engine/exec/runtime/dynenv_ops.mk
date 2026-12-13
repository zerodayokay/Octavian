// Why: `with` statements, sloppy `eval` var scopes, and nested static scopes require
// dynamic environment-chain lookup, mutation, typeof, delete, and base-object ops.
// What: PushWith, PushEvalScope, PushStaticScope and the shared environment lookup helpers.
// How: walks the frame's dynamic environment chain while rooting objects and checking
// @@unscopables via Temps across property lookups and getter calls.

import oct_base.bits
import oct_front.lumen
import oct_heap.stack
import oct_heap.word
import oct_object.closure
import oct_object.prop
import oct_object.realm
import oct_object.value

/// Result of looking up `atom` in a `DynEnvKind.Static` record.
struct StaticBindingHit {
    cell_word: word.Value
    flags: u8
}

// ECMA-262 14.11.2 WithStatement (`Op.PushWith d, o, outer`): ToObject(o) wrapped in a `DynEnvKind.With` record.
PushWithAt(env: mut Env, fp: u64, x: &Exited): word.Value {
    o := In(&*env, fp, x, 1)
    outer := In(&*env, fp, x, 2)
    t := ReserveTopWith(env, &[o, outer]) else {
        return word.Exc
    }
    defer Release(env, t)
    obj := ToObject(env, t.Load(&*env.vs, 0))
    if word.IsSentinel(obj) {
        return obj
    }
    t.Store(mut *env.vs, 0, obj)
    var h := HeapOf(mut *env.s)
    idx := closure.NewWithEnv(mut h, t.Load(&*env.vs, 0), t.Load(&*env.vs, 1)) else err {
        return Fault(env, err)
    }
    return word.EncodeObjectUnchecked(idx)
}

// `Op.PushEvalScope d, outer`: creates a `DynEnvKind.EvalVars` record with lazy variable table (`undefined`).
PushEvalScopeAt(env: mut Env, fp: u64, x: &Exited): word.Value {
    outer := In(&*env, fp, x, 1)
    t := ReserveTopWith(env, &[outer]) else {
        return word.Exc
    }
    defer Release(env, t)
    var h := HeapOf(mut *env.s)
    idx := closure.NewEvalVarsEnv(mut h, t.Load(&*env.vs, 0)) else err {
        return Fault(env, err)
    }
    return word.EncodeObjectUnchecked(idx)
}

// `Op.PushStaticScope d, cells, outer, k`: allocates a `CaptureList` of `[cells[0..count-1], fn_index]`
// and wraps it in a `DynEnvKind.Static` record carrying `k` (`ScopeDesc` constant index in `fn_index`).
PushStaticScopeAt(env: mut Env, fp: u64, x: &Exited): word.Value {
    run := x.ins.operands[1]
    first := Trunc[u32](run.val)
    count := Cast[int](run.count)
    outer := In(&*env, fp, x, 2)
    const_idx := Trunc[u32](x.ins.operands[3].val)
    fn_index := stack.DecodeFrameFnIndex(env.vs.ReadFrameCell(fp, stack.CellCodeRecord))

    t := ReserveTopWith(env, &[outer, word.Undefined]) else {
        return word.Exc
    }
    defer Release(env, t)
    var sc := env.scratch.Sub() else {
        return InternalIn(env)
    }
    defer sc.Free()
    vals := sc.Slice[word.Value](count + 1) else {
        return Fault(env, OutOfMemory)
    }
    for i in 0..count {
        vals[i] = env.vs.ReadReg(fp, first +% Trunc[u32](Cast[u64](i)))
    }
    vals[count] = value.FromNumber(f64(fn_index))
    var h := HeapOf(mut *env.s)
    cap_list := closure.NewCaptureList(mut h, vals[..]) else err {
        return Fault(env, err)
    }
    t.Store(mut *env.vs, 1, word.EncodeObjectUnchecked(cap_list))
    var h2 := HeapOf(mut *env.s)
    idx := closure.NewStaticEnv(mut h2, const_idx, word.RefIndex(t.Load(&*env.vs, 1)), t.Load(&*env.vs, 0)) else err {
        return Fault(env, err)
    }
    return word.EncodeObjectUnchecked(idx)
}

// A ScopeDesc entry stores a little-endian atom followed by its flags.
const BindingAtomBytes: int = 4
const BindingEntryBytes: int = BindingAtomBytes + 1

// Look directly in immutable, verified bytecode. Only an index and flags
// escape the shared borrow. There is no per-lookup scratch copy.
StaticBindingIndex(env: &Env, hdr: &StaticEnvHeader, atom: u32): ?(index: u32, flags: u8) {
    fn_index := hdr.fn_index
    const_idx := hdr.const_idx
    img := env.code.States().Verified(fn_index) else {
        return none
    }
    bytes := img.Bytes()
    consts := RayRt.Consts(bytes)
    at := lumen.ImageConstBytes * Cast[int](const_idx)
    if at < 0 || at + lumen.ImageConstBytes > consts.Len() || consts[at + 28] != lumen.ConstTagToU8(lumen.ConstTag.ScopeDesc) {
        return none
    }
    sec := bits.ReadU32LE(bytes, lumen.ImageDirOffset + 8 * lumen.ImageSecBlob) else {
        return none
    }
    off := bits.ReadU32LE(consts, at + 20) else {
        return none
    }
    len := bits.ReadU32LE(consts, at + 24) else {
        return none
    }
    start := Cast[int](sec) + Cast[int](off)
    end := start + Cast[int](len)
    if start < Cast[int](sec) || end < start || end > bytes.Len() {
        return none
    }
    blob := bytes[start..end]
    count := blob.Len() / BindingEntryBytes
    if count > Cast[int](hdr.n -% 1) {
        return none
    }
    for i in 0..count {
        pos := i * BindingEntryBytes
        name := bits.ReadU32LE(blob, pos) else {
            return none
        }
        if name == atom {
            return some((index: Cast[u32](i), flags: blob[pos + BindingAtomBytes]))
        }
    }
    return none
}

struct StaticEnvHeader {
    const_idx: u32
    cap_list: u32
    n: u32
    fn_index: u32
}

ReadStaticEnvHeader(env: mut Env, dyn_idx: u32): ?StaticEnvHeader {
    var h := HeapOf(mut *env.s)
    const_idx := closure.EnvDescriptor(&h, dyn_idx)
    obj_w := closure.EnvObject(&h, dyn_idx)
    if !word.IsObject(obj_w) {
        return none
    }
    cap_list := word.RefIndex(obj_w)
    n := closure.CaptureListLen(&h, cap_list)
    if n < 2 {
        return none
    }
    fn_w := closure.LoadCaptureListAt(&h, cap_list, n, n -% 1)
    if !word.IsNumber(fn_w) {
        return none
    }
    return some(StaticEnvHeader(const_idx: const_idx, cap_list: cap_list, n: n, fn_index: Cast[u32](value.NumberValue(fn_w))))
}

// Looks up `atom` inside a `DynEnvKind.Static` record `dyn_idx`.
FindStaticBinding(env: mut Env, dyn_idx: u32, atom: u32): ?StaticBindingHit {
    hdr := ReadStaticEnvHeader(env, dyn_idx) else {
        return none
    }
    entry := StaticBindingIndex(&*env, &hdr, atom) else {
        return none
    }
    var h := HeapOf(mut *env.s)
    cw := closure.LoadCaptureListAt(&h, hdr.cap_list, hdr.n, entry.index)
    return some(StaticBindingHit(cell_word: cw, flags: entry.flags))
}

// ECMA-262 9.1.1.2.1 Object Environment Record HasBinding (with `@@unscopables` check).
// Returns `word.True` if `t[obj_slot]` has a visible binding for `atom`, `word.False` if absent/unscopable, or sentinel.
WithHasBinding(env: mut Env, t: &Temps, obj_slot: u64, atom: u32): word.Value {
    // 1-2. Let foundBinding be ? HasProperty(bindings, N). If foundBinding is false, return false.
    has := ObjectHasProperty(env, word.RefIndex(t.Load(&*env.vs, obj_slot)), prop.AtomPropertyKey(env.s.Cells(), atom))
    if word.IsSentinel(has) || has != word.True {
        return has
    }
    // 5-9. Check %Symbol.unscopables%.
    if env.names.unscopables == 0 {
        return word.True
    }
    unscop := GenericGetKeyed(env, t.Load(&*env.vs, obj_slot), word.EncodeSymbolUnchecked(env.names.unscopables))
    if word.IsSentinel(unscop) {
        return unscop
    }
    if word.IsObject(unscop) {
        blocked := GenericGetNamed(env, unscop, atom)
        if word.IsSentinel(blocked) {
            return blocked
        }
        if ToBoolean(env, blocked) == word.True {
            return word.False
        }
    }
    return word.True
}

// Helper: reads kind, object, and outer of `DynEnv` at `t[cur_slot]`, advancing `t[next_slot]` to `outer`.
ReadDynEnvStep(env: mut Env, t: &Temps, cur_slot: u64, obj_slot: u64, next_slot: u64): ?closure.DynEnvKind {
    cur := t.Load(&*env.vs, cur_slot)
    if !word.IsObject(cur) {
        return none
    }
    idx := word.RefIndex(cur)
    var h := HeapOf(mut *env.s)
    if h.ShapeId(idx) != closure.DynEnvLayout {
        return none
    }
    k := closure.EnvKind(&h, idx) else {
        return none
    }
    obj := closure.EnvObject(&h, idx)
    outer := if o := closure.EnvOuter(&h, idx) { word.EncodeObjectUnchecked(o) } else { word.Undefined }
    t.Store(mut *env.vs, obj_slot, obj)
    t.Store(mut *env.vs, next_slot, outer)
    return some(k)
}

// Helper: returns true if eval variable table object `tbl` has own property `atom`.
EvalTableHas(env: mut Env, tbl: word.Value, atom: u32): bool {
    if !word.IsObject(tbl) {
        return false
    }
    own := GetOwnPropertyStatus(env, word.RefIndex(tbl), prop.AtomPropertyKey(env.s.Cells(), atom))
    return own.outcome == ProxyOwnOutcome.Found
}

// ECMA-262 19.2.1.3 EvalDeclarationInstantiation step 3.d. A var cannot
// cross a conflicting lexical binding on the way to the variable environment.
CheckEvalDeclaration(env: mut Env, dyn: word.Value, atom: u32): word.Value {
    t := ReserveTopWith(env, &[dyn, word.Undefined, word.Undefined]) else {
        return word.Exc
    }
    defer Release(env, t)
    for word.IsObject(t.Load(&*env.vs, 0)) {
        kind := ReadDynEnvStep(env, &t, 0, 1, BindingOuter) else {
            return InternalIn(env)
        }
        if kind == closure.DynEnvKind.EvalVars {
            break
        }
        if kind == closure.DynEnvKind.Static {
            if hit := FindStaticBinding(env, word.RefIndex(t.Load(&*env.vs, 0)), atom) {
                if (hit.flags & lumen.ScopeEntryBlocksVar) != 0 {
                    return ThrowIn(env, ErrorKind.SyntaxError, "Identifier has already been declared")
                }
            }
        }
        t.Store(mut *env.vs, 0, t.Load(&*env.vs, BindingOuter))
    }
    return word.Undefined
}

/// Ensures the nearest `DynEnvKind.EvalVars` in `dyn` has a backing `null`-proto variable table and returns it,
/// or `word.Undefined` when no `EvalVars` record exists in `dyn` (so sloppy eval `var`s go to the global object).
EnsureNearestEvalVarTable(env: mut Env, dyn: word.Value): word.Value {
    t := ReserveTopWith(env, &[dyn, word.Undefined, word.Undefined]) else {
        return word.Exc
    }
    defer Release(env, t)
    for word.IsObject(t.Load(&*env.vs, 0)) {
        k := ReadDynEnvStep(env, &t, 0, 1, 2) else {
            return InternalIn(env)
        }
        if k == closure.DynEnvKind.EvalVars {
            existing := t.Load(&*env.vs, 1)
            if word.IsObject(existing) {
                return existing
            }
            tbl := NewOrdinaryObjectWithNull(env, word.Null, realm.IntrinsicId.ObjectProto) else err {
                return Fault(env, err)
            }
            t.Store(mut *env.vs, 1, tbl)
            var h := HeapOf(mut *env.s)
            if !closure.SetEvalTable(mut h, word.RefIndex(t.Load(&*env.vs, 0)), t.Load(&*env.vs, 1)) {
                return InternalIn(env)
            }
            return t.Load(&*env.vs, 1)
        }
        t.Store(mut *env.vs, 0, t.Load(&*env.vs, 2))
    }
    return word.Undefined
}
