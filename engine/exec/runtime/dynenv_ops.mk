// Why: `with` statements, sloppy `eval` var scopes, and nested static scopes require
// dynamic environment-chain lookup, mutation, typeof, delete, and base-object ops.
// What: internal handlers for PushWith, PushEvalScope, PushStaticScope, LdName, StName,
// TypeOfName, DeleteName, and WithBaseObject.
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
    t := ReserveTopWith(env, [o, outer][..]) else {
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
    t := ReserveTopWith(env, [outer][..]) else {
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

    t := ReserveTopWith(env, [outer, word.Undefined][..]) else {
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

// Reads `ScopeDesc` blob from `fn_index`'s verified image at `const_idx`.
CopyScopeDescBlob(env: &Env, fn_index: u32, const_idx: u32, sc: &Arena): ?[]u8 from sc {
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
    n := end - start
    out := sc.Slice[u8](n) else {
        return none
    }
    for i in 0..n {
        out[i] = bytes[start + i]
    }
    return some(out[..])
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
    var sc := env.scratch.Sub() else {
        return none
    }
    defer sc.Free()
    blob := CopyScopeDescBlob(&*env, hdr.fn_index, hdr.const_idx, &sc) else {
        return none
    }
    entries := blob.Len() / 5
    cell_count := Cast[int](hdr.n -% 1)
    for i in 0..entries {
        if i >= cell_count {
            break
        }
        ea := bits.ReadU32LE(blob, i * 5) else {
            return none
        }
        if ea == atom {
            flags := blob[i * 5 + 4]
            var h2 := HeapOf(mut *env.s)
            cw := closure.LoadCaptureListAt(&h2, hdr.cap_list, hdr.n, Trunc[u32](Cast[u64](i)))
            return some(StaticBindingHit(cell_word: cw, flags: flags))
        }
    }
    return none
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

// `Op.LdName d, env, k, f`: resolves `atom` along `dynenv`, falling back to `GenericGetGlobal`.
LdNameAt(env: mut Env, fp: u64, x: &Exited): word.Value {
    dyn := In(&*env, fp, x, 1)
    atom := x.k
    if atom == NoAtom {
        return InternalIn(env)
    }
    // Temps: 0=cur_dyn, 1=obj, 2=next_dyn.
    t := ReserveTopWith(env, [dyn, word.Undefined, word.Undefined][..]) else {
        return word.Exc
    }
    defer Release(env, t)
    for word.IsObject(t.Load(&*env.vs, 0)) {
        k := ReadDynEnvStep(env, &t, 0, 1, 2) else {
            return InternalIn(env)
        }
        match k {
            .With {
                has := WithHasBinding(env, &t, 1, atom)
                if word.IsSentinel(has) {
                    return has
                }
                if has == word.True {
                    return GenericGetNamed(env, t.Load(&*env.vs, 1), atom)
                }
            }
            .EvalVars {
                if EvalTableHas(env, t.Load(&*env.vs, 1), atom) {
                    return GenericGetNamed(env, t.Load(&*env.vs, 1), atom)
                }
            }
            .Static {
                if hit := FindStaticBinding(env, word.RefIndex(t.Load(&*env.vs, 0)), atom) {
                    return LoadCellIn(env, hit.cell_word, (hit.flags & lumen.ScopeEntryTdz) != 0)
                }
            }
        }
        t.Store(mut *env.vs, 0, t.Load(&*env.vs, 2))
    }
    return GenericGetGlobal(env, atom)
}

// `Op.WithBaseObject fn, this, env, k, f` (ECMA-262 13.3.6.1 step 4.a): writes BOTH op0 (`fn`) and op1 (`this`).
WithBaseObjectAt(env: mut Env, fp: u64, x: &Exited): Resume {
    fn_reg := Reg(x, 0)
    this_reg := Reg(x, 1)
    dyn := In(&*env, fp, x, 2)
    atom := x.k
    if atom == NoAtom {
        return Resume(fp: fp, pc: x.ins.pc, raise: InternalIn(env))
    }
    t := ReserveTopWith(env, [dyn, word.Undefined, word.Undefined][..]) else {
        return Resume(fp: fp, pc: x.ins.pc, raise: word.Exc)
    }
    defer Release(env, t)
    for word.IsObject(t.Load(&*env.vs, 0)) {
        k := ReadDynEnvStep(env, &t, 0, 1, 2) else {
            return Resume(fp: fp, pc: x.ins.pc, raise: InternalIn(env))
        }
        match k {
            .With {
                has := WithHasBinding(env, &t, 1, atom)
                if word.IsSentinel(has) {
                    return Resume(fp: fp, pc: x.ins.pc, raise: has)
                }
                if has == word.True {
                    val := GenericGetNamed(env, t.Load(&*env.vs, 1), atom)
                    if word.IsSentinel(val) {
                        return Resume(fp: fp, pc: x.ins.pc, raise: val)
                    }
                    env.vs.WriteReg(fp, fn_reg, val)
                    env.vs.WriteReg(fp, this_reg, t.Load(&*env.vs, 1))
                    return Resume(fp: fp, pc: x.next, raise: word.Undefined)
                }
            }
            .EvalVars {
                if EvalTableHas(env, t.Load(&*env.vs, 1), atom) {
                    val := GenericGetNamed(env, t.Load(&*env.vs, 1), atom)
                    if word.IsSentinel(val) {
                        return Resume(fp: fp, pc: x.ins.pc, raise: val)
                    }
                    env.vs.WriteReg(fp, fn_reg, val)
                    env.vs.WriteReg(fp, this_reg, word.Undefined)
                    return Resume(fp: fp, pc: x.next, raise: word.Undefined)
                }
            }
            .Static {
                if hit := FindStaticBinding(env, word.RefIndex(t.Load(&*env.vs, 0)), atom) {
                    val := LoadCellIn(env, hit.cell_word, (hit.flags & lumen.ScopeEntryTdz) != 0)
                    if word.IsSentinel(val) {
                        return Resume(fp: fp, pc: x.ins.pc, raise: val)
                    }
                    env.vs.WriteReg(fp, fn_reg, val)
                    env.vs.WriteReg(fp, this_reg, word.Undefined)
                    return Resume(fp: fp, pc: x.next, raise: word.Undefined)
                }
            }
        }
        t.Store(mut *env.vs, 0, t.Load(&*env.vs, 2))
    }
    val := GenericGetGlobal(env, atom)
    if word.IsSentinel(val) {
        return Resume(fp: fp, pc: x.ins.pc, raise: val)
    }
    env.vs.WriteReg(fp, fn_reg, val)
    env.vs.WriteReg(fp, this_reg, word.Undefined)
    return Resume(fp: fp, pc: x.next, raise: word.Undefined)
}

// `Op.StName env, k, v, f`: stores `v` into the first matching binding along `dynenv`, else `GenericSetGlobal`.
StNameAt(env: mut Env, fp: u64, x: &Exited): word.Value {
    dyn := In(&*env, fp, x, 0)
    v := In(&*env, fp, x, 2)
    atom := x.k
    if atom == NoAtom {
        return InternalIn(env)
    }
    // Temps: 0=cur_dyn, 1=obj, 2=next_dyn, 3=val.
    t := ReserveTopWith(env, [dyn, word.Undefined, word.Undefined, v][..]) else {
        return word.Exc
    }
    defer Release(env, t)
    for word.IsObject(t.Load(&*env.vs, 0)) {
        k := ReadDynEnvStep(env, &t, 0, 1, 2) else {
            return InternalIn(env)
        }
        match k {
            .With {
                has := WithHasBinding(env, &t, 1, atom)
                if word.IsSentinel(has) {
                    return has
                }
                if has == word.True {
                    return GenericSetNamed(env, t.Load(&*env.vs, 1), atom, t.Load(&*env.vs, 3), x.strict)
                }
            }
            .EvalVars {
                if EvalTableHas(env, t.Load(&*env.vs, 1), atom) {
                    return GenericSetNamed(env, t.Load(&*env.vs, 1), atom, t.Load(&*env.vs, 3), x.strict)
                }
            }
            .Static {
                if hit := FindStaticBinding(env, word.RefIndex(t.Load(&*env.vs, 0)), atom) {
                    if (hit.flags & lumen.ScopeEntryTdz) != 0 {
                        chk := LoadCellIn(env, hit.cell_word, true)
                        if word.IsSentinel(chk) {
                            return chk
                        }
                    }
                    if (hit.flags & lumen.ScopeEntryConst) != 0 {
                        return ThrowIn(env, ErrorKind.TypeError, "Assignment to constant variable.")
                    }
                    return StoreCellIn(env, hit.cell_word, t.Load(&*env.vs, 3), (hit.flags & lumen.ScopeEntryTdz) != 0)
                }
            }
        }
        t.Store(mut *env.vs, 0, t.Load(&*env.vs, 2))
    }
    return GenericSetGlobal(env, atom, t.Load(&*env.vs, 3), x.strict)
}

// `Op.TypeOfName d, env, k, f`: resolves `atom` along `dynenv` and returns typeof; undeclared returns `"undefined"`.
TypeOfNameAt(env: mut Env, fp: u64, x: &Exited): word.Value {
    dyn := In(&*env, fp, x, 1)
    atom := x.k
    if atom == NoAtom {
        return InternalIn(env)
    }
    t := ReserveTopWith(env, [dyn, word.Undefined, word.Undefined][..]) else {
        return word.Exc
    }
    defer Release(env, t)
    for word.IsObject(t.Load(&*env.vs, 0)) {
        k := ReadDynEnvStep(env, &t, 0, 1, 2) else {
            return InternalIn(env)
        }
        match k {
            .With {
                has := WithHasBinding(env, &t, 1, atom)
                if word.IsSentinel(has) {
                    return has
                }
                if has == word.True {
                    v := GenericGetNamed(env, t.Load(&*env.vs, 1), atom)
                    if word.IsSentinel(v) {
                        return v
                    }
                    return TypeOfIn(env, v)
                }
            }
            .EvalVars {
                if EvalTableHas(env, t.Load(&*env.vs, 1), atom) {
                    v := GenericGetNamed(env, t.Load(&*env.vs, 1), atom)
                    if word.IsSentinel(v) {
                        return v
                    }
                    return TypeOfIn(env, v)
                }
            }
            .Static {
                if hit := FindStaticBinding(env, word.RefIndex(t.Load(&*env.vs, 0)), atom) {
                    v := LoadCellIn(env, hit.cell_word, (hit.flags & lumen.ScopeEntryTdz) != 0)
                    if word.IsSentinel(v) {
                        return v
                    }
                    return TypeOfIn(env, v)
                }
            }
        }
        t.Store(mut *env.vs, 0, t.Load(&*env.vs, 2))
    }
    return TypeOfGlobalIn(env, atom)
}

// `Op.DeleteName d, env, k, f`: deletes `atom` from `With`/`EvalVars` (false for `Static`), else `GenericDeleteGlobal`.
DeleteNameAt(env: mut Env, fp: u64, x: &Exited): word.Value {
    dyn := In(&*env, fp, x, 1)
    atom := x.k
    if atom == NoAtom {
        return InternalIn(env)
    }
    t := ReserveTopWith(env, [dyn, word.Undefined, word.Undefined][..]) else {
        return word.Exc
    }
    defer Release(env, t)
    for word.IsObject(t.Load(&*env.vs, 0)) {
        k := ReadDynEnvStep(env, &t, 0, 1, 2) else {
            return InternalIn(env)
        }
        match k {
            .With {
                has := WithHasBinding(env, &t, 1, atom)
                if word.IsSentinel(has) {
                    return has
                }
                if has == word.True {
                    return GenericDeleteNamed(env, t.Load(&*env.vs, 1), atom, x.strict)
                }
            }
            .EvalVars {
                if EvalTableHas(env, t.Load(&*env.vs, 1), atom) {
                    return GenericDeleteNamed(env, t.Load(&*env.vs, 1), atom, x.strict)
                }
            }
            .Static {
                if FindStaticBinding(env, word.RefIndex(t.Load(&*env.vs, 0)), atom).IsSome() {
                    return word.False
                }
            }
        }
        t.Store(mut *env.vs, 0, t.Load(&*env.vs, 2))
    }
    return GenericDeleteGlobal(env, atom)
}

/// Ensures the nearest `DynEnvKind.EvalVars` in `dyn` has a backing `null`-proto variable table and returns it,
/// or `word.Undefined` when no `EvalVars` record exists in `dyn` (so sloppy eval `var`s go to the global object).
EnsureNearestEvalVarTable(env: mut Env, dyn: word.Value): word.Value {
    t := ReserveTopWith(env, [dyn, word.Undefined, word.Undefined][..]) else {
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
