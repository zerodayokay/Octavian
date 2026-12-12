// Why: class evaluation and instantiation need runtime support for heritage wiring,
// super property lookup, and #private fields, methods, and accessors.
// What: InitializeInstanceElements and internal class/private-brand runtime handlers.
// How: allocates PrivateName cells and per-instance brand records on the heap and roots
// all receiver, constructor, and value references in Temps across allocations and calls.

import oct_base.bits
import oct_front.lumen
import oct_heap.cage
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.prop
import oct_object.realm
import oct_object.shape
import oct_object.symbol

// Allocates a fresh PrivateName cell (PN1) described by `desc_atom` (or `env.names.empty`).
AllocPrivateName(env: mut Env, desc_atom: u32): ?u32 {
    desc := if desc_atom != 0 && desc_atom != NoAtom { desc_atom } else { env.names.empty }
    if pinned := mut env.pinned_syms {
        if hg := env.hash_gen {
            pn := symbol.NewPrivateName(mut *env.s, mut **pinned, hg, desc) else {
                _ = Fault(env, OutOfMemory)
                return none
            }
            return some(pn)
        }
    }
    // Minimal test fallback when `env.pinned_syms` / `env.hash_gen` are not wired: allocate in old space.
    var h := HeapOf(mut *env.s)
    idx := h.Alloc(symbol.SymbolCellBytes, symbol.FormSymbol, symbol.FlagPrivateName) else err {
        _ = Fault(env, err)
        return none
    }
    id_hash := idx ^ 0x9E37_79B9
    key_hash := (id_hash *% 0x85EB_CA6B) ^ (id_hash >> 13)
    if !h.StoreRaw64(idx, symbol.SymbolCellBytes, 8, u64(id_hash) | (u64(key_hash) << 32)) || !h.InitValue(idx, symbol.SymbolCellBytes, 16, word.EncodeStringUnchecked(desc)) {
        _ = InternalIn(env)
        return none
    }
    return some(idx)
}

// Each execution of ClassDefinitionEvaluation gets an independent brand.
NewPrivateNameAt(env: mut Env, atom: u32): word.Value {
    pn := AllocPrivateName(env, atom) else {
        return word.Exc
    }
    return word.EncodeSymbolUnchecked(pn)
}

// Reads private element keyed by PrivateName `pn_idx` on object `obj_idx`.
FindPrivateOnObj(env: mut Env, obj_idx: u32, pn_idx: u32): ?elements.Property {
    var h := HeapOf(mut *env.s)
    key := prop.SymbolPropertyKey(prop.CellsOf(&h), pn_idx)
    keys := KeysOf(&h)
    return prop.GetOwnProperty[prop.CellKeys](&h, env.ss, &keys, obj_idx, key)
}

// Adds a new private element (field or brand/method/accessor) keyed by PrivateName `pn_idx` onto `t[obj_slot]`
// with value `t[val_slot]` and a descriptor matching its private element kind.
// Throws TypeError if already present on `obj` (ECMA-262 7.3.27 / 7.3.28).
AddPrivateOnRooted(env: mut Env, t: &Temps, obj_slot: u64, pn_idx: u32, val_slot: u64, kind: shape.PrivateKind): word.Value {
    if hit := AddInlinePrivate(env, t, obj_slot, pn_idx, val_slot, kind) { return hit }
    attrs := shape.PrivateAttrs(kind)
    // Check existing & grow overflow store while obj + val stay rooted.
    res_check := CheckPrivateLayout(env, word.RefIndex(t.Load(&*env.vs, obj_slot)), pn_idx)
    if res_check.present {
        return ThrowIn(env, ErrorKind.TypeError, "Cannot initialize private element twice on the same object")
    }
    is_dict := res_check.is_dict
    need_ov := res_check.grow_cap
    pn_hash := res_check.pn_hash
    if cap := need_ov {
        var h_ov := HeapOf(mut *env.s)
        ov := prop.AllocOverflow(mut h_ov, cap) else err {
            return Fault(env, err)
        }
        prop.InstallOverflow(mut h_ov, word.RefIndex(t.Load(&*env.vs, obj_slot)), ov, cap) else err {
            return Fault(env, err)
        }
    }
    if is_dict {
        var h_d := HeapOf(mut *env.s)
        obj_d := word.RefIndex(t.Load(&*env.vs, obj_slot))
        ov := h_d.LoadU32(obj_d, cage.ObjectHeaderBytes, cage.OffOverflow)
        tbl := elements.TableRef(obj: obj_d, owner_off: cage.OffOverflow, idx: ov)
        _ = elements.TablePut(mut h_d, &tbl, word.EncodeSymbolUnchecked(pn_idx), pn_hash, t.Load(&*env.vs, val_slot), attrs, false) else err {
            return Fault(env, err)
        }
        return word.Undefined
    }
    ag := env.agent else {
        // Minimal test without AgentShapes: transition to dictionary mode or fall back cleanly.
        var h_f := HeapOf(mut *env.s)
        keys := KeysOf(&h_f)
        prop.ToDictionaryMode[prop.CellKeys](mut h_f, env.ss, none, &keys, word.RefIndex(t.Load(&*env.vs, obj_slot))) else err {
            return Fault(env, err)
        }
        obj_f := word.RefIndex(t.Load(&*env.vs, obj_slot))
        ov := h_f.LoadU32(obj_f, cage.ObjectHeaderBytes, cage.OffOverflow)
        tbl := elements.TableRef(obj: obj_f, owner_off: cage.OffOverflow, idx: ov)
        _ = elements.TablePut(mut h_f, &tbl, word.EncodeSymbolUnchecked(pn_idx), pn_hash, t.Load(&*env.vs, val_slot), attrs, false) else err {
            return Fault(env, err)
        }
        return word.Undefined
    }
    var h := HeapOf(mut *env.s)
    sid := h.ShapeId(word.RefIndex(t.Load(&*env.vs, obj_slot)))
    added := env.ss.AddPrivate(ag, sid, pn_idx, pn_hash, kind, false) else err {
        return Fault(env, err)
    }
    if added.fault == shape.PrivateFault.Present {
        return ThrowIn(env, ErrorKind.TypeError, "Cannot initialize private element twice on the same object")
    }
    if added.fault == shape.PrivateFault.NotExtensible {
        return ThrowIn(env, ErrorKind.TypeError, "Cannot add private element to non-extensible object")
    }
    rec := env.ss.GetShape(added.shape)
    loc := shape.ResolveSlot(&rec, added.slot)
    if loc.is_inline {
        sz := cell.ObjectCellSize(u32(rec.internal_words), u32(rec.inline_cap))
        if !h.StoreValue(word.RefIndex(t.Load(&*env.vs, obj_slot)), sz, loc.inline_byte_offset, t.Load(&*env.vs, val_slot)) {
            return InternalIn(env)
        }
    } else {
        ov := h.LoadU32(word.RefIndex(t.Load(&*env.vs, obj_slot)), cage.ObjectHeaderBytes, cage.OffOverflow)
        ov_cap := h.LoadU32(ov, cell.OverflowHeaderBytes, cell.OffOverflowCap)
        if !h.StoreValue(ov, cell.OverflowCellSize(ov_cap), cell.OverflowSlotOffset(loc.overflow_slot_index), t.Load(&*env.vs, val_slot)) {
            return InternalIn(env)
        }
    }
    if !h.SetShapeId(word.RefIndex(t.Load(&*env.vs, obj_slot)), added.shape) {
        return InternalIn(env)
    }
    return word.Undefined
}

struct PrivateLayoutCheck {
    present: bool
    is_dict: bool
    grow_cap: ?u32
    pn_hash: u32
}

CheckPrivateLayout(env: mut Env, obj_idx: u32, pn_idx: u32): PrivateLayoutCheck {
    var h := HeapOf(mut *env.s)
    key := prop.SymbolPropertyKey(prop.CellsOf(&h), pn_idx)
    keys := KeysOf(&h)
    present := prop.GetOwnProperty[prop.CellKeys](&h, env.ss, &keys, obj_idx, key).IsSome()
    sid := h.ShapeId(obj_idx)
    rec := env.ss.GetShape(sid)
    is_dict := (rec.flags & shape.ShapeFlagDictionary) != 0
    var grow_cap: ?u32 = none
    if !is_dict && !present {
        slot := u32(rec.prop_count)
        if slot >= u32(rec.inline_cap) {
            grow_cap = prop.OverflowGrowth(&h, obj_idx, slot -% u32(rec.inline_cap) +% 1)
        }
    }
    return PrivateLayoutCheck(present: present, is_dict: is_dict, grow_cap: grow_cap, pn_hash: key.hash)
}

// ECMA-262 15.7.14 ClassDefinitionEvaluation (`Op.CreateClass d, ctor, parent, k`).
CreateClassAt(env: mut Env, fp: u64, x: &Exited): word.Value {
    ctor_k := Trunc[u32](x.ins.operands[1].val)
    bp_k := Trunc[u32](x.ins.operands[3].val)
    var sc := env.scratch.Sub() else {
        return InternalIn(env)
    }
    defer sc.Free()
    // Extract ctor_fn_index and ClassBlueprint blob while env.code is borrowed shared.
    var ctor_fn_idx: u32 = NoAtom
    if img := FrameImage(&*env.code, &*env.vs, fp) {
        ctor_fn_idx = ConstField(RayRt.Consts(img.Bytes()), ctor_k, lumen.ConstTag.Function)
    }
    if ctor_fn_idx == NoAtom {
        return InternalIn(env)
    }
    bp_entry := CopyConstEntryFromFrame(&*env, fp, bp_k, lumen.ConstTag.ClassBlueprint, &sc) else {
        return InternalIn(env)
    }
    blob := bp_entry.blob
    if blob.Len() < ClassHeaderBytes {
        return InternalIn(env)
    }
    name_atom := bits.ReadU32LE(blob, 0) else {
        return InternalIn(env)
    }
    has_super := blob[4] != 0
    pc_u := bits.ReadU32LE(blob, 5) else {
        return InternalIn(env)
    }
    priv_cnt := Cast[int](pc_u)
    fc_u := bits.ReadU32LE(blob, 9) else {
        return InternalIn(env)
    }
    field_cnt := Cast[int](fc_u)
    if ClassHeaderBytes + priv_cnt * ClassNameBytes + field_cnt * ClassFieldBytes > blob.Len() {
        return InternalIn(env)
    }

    // 0=parent, 1=ctor parent, 2=prototype parent, 3=prototype, 4=class,
    // 5=plan, 6=key, 7=method or initializer, 8=second accessor.
    init_cc := [In(&*env, fp, x, 2), word.Undefined, word.Undefined, word.Undefined, word.Undefined, word.Undefined, word.Undefined, word.Undefined, word.Undefined]
    t := ReserveTopWith(env, &init_cc) else {
        return word.Exc
    }
    defer Release(env, t)

    // Steps 5-8: Determine constructorParent and protoParent from heritage expression.
    if !has_super {
        t.Store(mut *env.vs, 1, env.realm.GetIntrinsic(realm.IntrinsicId.FunctionProto))
        t.Store(mut *env.vs, 2, env.realm.GetIntrinsic(realm.IntrinsicId.ObjectProto))
    } else {
        pv := t.Load(&*env.vs, 0)
        if word.IsNull(pv) {
            t.Store(mut *env.vs, 1, env.realm.GetIntrinsic(realm.IntrinsicId.FunctionProto))
            t.Store(mut *env.vs, 2, word.Null)
        } else {
            if !IsConstructor(env, pv) {
                return ThrowIn(env, ErrorKind.TypeError, "Class extends value is not a constructor or null")
            }
            pp := GenericGetNamed(env, t.Load(&*env.vs, 0), env.names.prototype)
            if word.IsSentinel(pp) {
                return pp
            }
            if !word.IsObject(pp) && !word.IsNull(pp) {
                return ThrowIn(env, ErrorKind.TypeError, "Class extends value does not have valid prototype property")
            }
            t.Store(mut *env.vs, 1, t.Load(&*env.vs, 0))
            t.Store(mut *env.vs, 2, pp)
        }
    }

    // Step 9: Let proto be OrdinaryObjectCreate(protoParent).
    proto := NewOrdinaryObjectWithNull(env, t.Load(&*env.vs, 2), realm.IntrinsicId.ObjectProto) else err {
        return Fault(env, err)
    }
    t.Store(mut *env.vs, 3, proto)

    // Step 11-16: Instantiate constructor closure with [[HomeObject]] = proto, [[Prototype]] = ctor_proto,
    // non-writable non-configurable .prototype = proto, and proto.constructor = cls.
    cls := CreateClosureWithHome(env, fp, Reg(x, 0), ctor_fn_idx, t.Load(&*env.vs, 3))
    if word.IsSentinel(cls) {
        return cls
    }
    t.Store(mut *env.vs, 4, cls)
    if t.Load(&*env.vs, 1) != env.realm.GetIntrinsic(realm.IntrinsicId.FunctionProto) {
        sp := SetPrototypeOf(env, word.RefIndex(t.Load(&*env.vs, 4)), t.Load(&*env.vs, 1))
        if word.IsSentinel(sp) {
            return sp
        }
    }
    proto_desc := PropertyDescriptor(
        present: DescValue | DescWritable | DescEnumerable | DescConfigurable,
        attrs: 0,
        value: t.Load(&*env.vs, 3),
        get: word.Undefined,
        set: word.Undefined,
    )
    dp := DefineOwnProperty(env, word.RefIndex(t.Load(&*env.vs, 4)), prop.AtomPropertyKey(env.s.Cells(), env.names.prototype), &proto_desc)
    if word.IsSentinel(dp) {
        return dp
    }
    ctor_desc := PropertyDescriptor(
        present: DescValue | DescWritable | DescEnumerable | DescConfigurable,
        attrs: shape.AttrWritable | shape.AttrConfigurable,
        value: t.Load(&*env.vs, 4),
        get: word.Undefined,
        set: word.Undefined,
    )
    dc := DefineOwnProperty(env, word.RefIndex(t.Load(&*env.vs, 3)), prop.AtomPropertyKey(env.s.Cells(), env.names.constructor), &ctor_desc)
    if word.IsSentinel(dc) {
        return dc
    }
    if name_atom != 0 && name_atom != NoAtom {
        sn := SetFunctionNameIn(env, t.Load(&*env.vs, 4), word.EncodeStringUnchecked(name_atom), lumen.NamePrefixNone)
        if word.IsSentinel(sn) {
            return sn
        }
    }

    return BuildClassElements(env, &t, fp, Reg(x, 0), &sc, blob, priv_cnt, field_cnt)
}

ReadArrayElemIn(env: mut Env, arr_idx: u32, i: u32): word.Value {
    var h := HeapOf(mut *env.s)
    return elements.GetElement(&h, arr_idx, i) else {
        word.Undefined
    }
}

// ECMA-262 7.3.33 InitializeInstanceElements (sec-initializeinstanceelements)
/// Install the private methods, then run field initializers in declaration
/// order. Re-read the list from its traced slot after every call.
export InitializeInstanceElements(env: mut Env, t: &Temps, obj_slot: u64, ctor_slot: u64): word.Value {
    ctor_w := t.Load(&*env.vs, ctor_slot)
    if !word.IsObject(ctor_w) {
        return word.Undefined
    }
    ctor := word.RefIndex(ctor_w)
    h := HeapOf(mut *env.s)
    if env.ss.GetShape(h.ShapeId(ctor)).instance_type != cell.InstanceClassConstructor {
        return word.Undefined
    }
    k := closure.CaptureCount(&h, ctor)
    if k == 0 {
        return InternalIn(env)
    }
    plan := closure.LoadCapture(&h, ctor, k, k -% 1)
    if word.IsUndefined(plan) {
        return word.Undefined
    }
    if !word.IsObject(plan) || h.ShapeId(word.RefIndex(plan)) != closure.CaptureListLayout {
        return InternalIn(env)
    }
    n := closure.CaptureListLen(&h, word.RefIndex(plan))
    // 0=plan, 1=receiver, 2=key or private name, 3=initializer or method.
    inputs := [plan, t.Load(&*env.vs, obj_slot), word.Undefined, word.Undefined]
    it := ReserveTopWith(env, &inputs) else {
        return word.Exc
    }
    defer Release(env, it)
    var i: u32 = 0
    for i < n {
        list := word.RefIndex(it.Load(&*env.vs, 0))
        flag_word := CaptureListAtIn(&*env, list, n, i)
        flags := Trunc[u8](Cast[u32](word.UnboxInt32(flag_word)))
        it.Store(mut *env.vs, 2, CaptureListAtIn(&*env, list, n, i +% 1))
        it.Store(mut *env.vs, 3, CaptureListAtIn(&*env, list, n, i +% 2))
        if (flags & lumen.ClassElemField) == 0 {
            // 2. PrivateMethodOrAccessorAdd for each method and accessor.
            r := AddPrivateOnRooted(env, &it, 1, word.RefIndex(it.Load(&*env.vs, 2)), 3, ClassPrivateKind(flags))
            if word.IsSentinel(r) {
                return r
            }
        } else {
            // 3. DefineField. A private initializer emits its own DefinePrivate.
            initializer := it.Load(&*env.vs, 3)
            init := word.IsObject(initializer)
            if init {
                result := if (flags & lumen.ClassElemComputed) != 0 {
                    Call(env, it.Load(&*env.vs, 3), it.Load(&*env.vs, 1), &[it.Load(&*env.vs, 2)])
                } else {
                    Call0(env, it.Load(&*env.vs, 3), it.Load(&*env.vs, 1))
                }
                if word.IsSentinel(result) {
                    return result
                }
                it.Store(mut *env.vs, 3, result)
            }
            if (flags & lumen.ClassElemPrivate) == 0 {
                dr := GenericDefineKeyed(env, it.Load(&*env.vs, 1), it.Load(&*env.vs, 2), it.Load(&*env.vs, 3))
                if word.IsSentinel(dr) {
                    return dr
                }
            } else if !init {
                pr := AddPrivateOnRooted(env, &it, 1, word.RefIndex(it.Load(&*env.vs, 2)), 3, shape.PrivateKind.Field)
                if word.IsSentinel(pr) {
                    return pr
                }
            }
        }
        i = i +% ClassEntryWords
    }
    return word.Undefined
}

ArrayLenIn(env: mut Env, arr_idx: u32): u32 {
    var h := HeapOf(mut *env.s)
    return elements.ArrayLength(&h, arr_idx)
}

// ECMA-262 13.3.7.2 GetSuperConstructor (sec-getsuperconstructor)
// The caller evaluates argument expressions only after this lookup.
SuperConstructor(env: mut Env, fp: u64): word.Value {
    ctx := ContextOf(&*env, fp)
    callee := LexicalCallee(&*env, fp, &ctx)
    if !word.IsObject(callee) {
        return InternalIn(env)
    }
    return GetPrototypeOf(env, word.RefIndex(callee))
}

// ECMA-262 13.3.7.1 SuperCall. The constructor and all argument registers
// stay live in the caller until Construct returns. Only spread uses a list.
SuperCallAt(env: mut Env, fp: u64, pc: u32, x: &Exited, is_spread: bool): Resume {
    ctx := ContextOf(&*env, fp)
    RayRt.Cov(&*env.s.agent_cx, CovConstruct)
    init := [LexicalCallee(&*env, fp, &ctx), LexicalNewTarget(env, fp, &ctx), In(&*env, fp, x, 2), word.Undefined]
    t := ReserveTopWith(env, &init) else {
        return Resume(fp: fp, pc: pc, raise: word.Exc)
    }
    defer Release(env, t)
    if !IsConstructor(env, t.Load(&*env.vs, 2)) {
        return Resume(fp: fp, pc: pc, raise: ThrowIn(env, ErrorKind.TypeError, "Super constructor is not a constructor"))
    }
    var res := word.Undefined
    if is_spread {
        var sc := env.scratch.Sub() else {
            return Resume(fp: fp, pc: pc, raise: InternalIn(env))
        }
        defer sc.Free()
        var args := List[word.Value].New(&sc)
        defer {
            _ = args.Done()
        }
        rd := ReadSpreadArgs(env, In(&*env, fp, x, 1), mut args)
        if word.IsSentinel(rd) {
            return Resume(fp: fp, pc: pc, raise: rd)
        }
        res = Invoke(env, t.Load(&*env.vs, 2), word.Undefined, t.Load(&*env.vs, 1), args.Items(), NoRun, true)
    } else {
        o := x.ins.operands[1]
        run := ArgRun(fp: fp, first: Trunc[u32](o.val), count: o.count)
        res = Invoke(env, t.Load(&*env.vs, 2), word.Undefined, t.Load(&*env.vs, 1), &NoArgs, run, true)
    }
    if word.IsSentinel(res) {
        return Resume(fp: fp, pc: pc, raise: res)
    }
    t.Store(mut *env.vs, 3, res)
    bound := BindSuperResult(env, fp, &ctx, &t, 3)
    if word.IsSentinel(bound) {
        return Resume(fp: fp, pc: pc, raise: bound)
    }
    // The new binding is visible to closures called by field initializers.
    if word.IsObject(t.Load(&*env.vs, 3)) {
        init_r := InitializeInstanceElements(env, &t, 3, 0)
        if word.IsSentinel(init_r) {
            return Resume(fp: fp, pc: pc, raise: init_r)
        }
    }
    return FinishCallAt(env, fp, pc, x, t.Load(&*env.vs, 3))
}

// Resolves `[[HomeObject]].[[Prototype]]` for `super.prop` / `super[key]` (ECMA-262 13.3.7.3).
SuperBaseObject(env: mut Env, fp: u64): word.Value {
    ctx := ContextOf(&*env, fp)
    this_v := ReceiverValue(env, fp, &ctx)
    if word.IsSentinel(this_v) {
        return this_v
    }
    callee := LexicalCallee(&*env, fp, &ctx)
    if !word.IsObject(callee) {
        return InternalIn(env)
    }
    var home := ReadHomeObjectIn(&*env, word.RefIndex(callee))
    if !word.IsObject(home) && (ctx.flags & lumen.FlagFieldContext) != 0 {
        // Static field initializers and blocks use the class itself.
        home = this_v
    }
    if !word.IsObject(home) {
        return InternalIn(env)
    }
    // null is a valid base. Reject it only at GetValue or PutValue.
    return GetPrototypeOf(env, word.RefIndex(home))
}

ReadHomeObjectIn(env: &Env, f_idx: u32): word.Value {
    return env.s.bt.CellLoadValue(env.s.c, f_idx, closure.OffFirstCapture, closure.OffHomeObject)
}

// The reference base lives in operand 2. A key coercion or assignment
// RHS may change the home object's prototype but cannot retarget this use.
// GetValue caches a computed key for subsequent PutValue. Both operations
// check a null base before key conversion, which may invoke arbitrary JS.
SuperPropertyAt(env: mut Env, fp: u64, x: &Exited, keyed: bool, write: bool): word.Value {
    if !word.IsObject(In(&*env, fp, x, 2)) {
        return ThrowIn(env, ErrorKind.TypeError, "Cannot access property of null super base")
    }
    recv := SuperReceiver(env, fp)
    if word.IsSentinel(recv) {
        return recv
    }
    t := ReserveTopWith(env, &[recv, word.Undefined]) else {
        return word.Exc
    }
    defer Release(env, t)
    if keyed {
        key_index := if write { 0 } else { 1 }
        key := ToPropertyKey(env, In(&*env, fp, x, key_index))
        if word.IsSentinel(key) {
            return key
        }
        t.Store(mut *env.vs, 1, key)
    } else if x.k == NoAtom {
        return InternalIn(env)
    }
    k := if keyed {
        KeyOf(env, t.Load(&*env.vs, 1)) else err {
            return Fault(env, err)
        }
    } else {
        prop.AtomPropertyKey(env.s.Cells(), x.k)
    }
    base := word.RefIndex(In(&*env, fp, x, 2))
    if !write {
        return GetProperty(env, base, k, t.Load(&*env.vs, 0))
    }
    r := SetProperty(env, base, k, In(&*env, fp, x, 1), t.Load(&*env.vs, 0))
    if word.IsSentinel(r) {
        return r
    }
    if r == word.False && x.strict {
        return ThrowIn(env, ErrorKind.TypeError, "Cannot assign to read only property of super")
    }
    return word.Undefined
}

// `Op.DefinePrivate o, n, v, f` (ECMA-262 7.3.27 PrivateFieldAdd)
DefinePrivateAt(env: mut Env, fp: u64, x: &Exited): word.Value {
    pn_w := LdCaptureAt(env, fp, Reg(x, 1))
    o := In(&*env, fp, x, 0)
    v := In(&*env, fp, x, 2)
    if !word.IsObject(o) {
        return ThrowIn(env, ErrorKind.TypeError, "Cannot define private field on non-object")
    }
    if !word.IsSymbol(pn_w) {
        return InternalIn(env)
    }
    t := ReserveTopWith(env, &[o, v, pn_w]) else {
        return word.Exc
    }
    defer Release(env, t)
    return AddPrivateOnRooted(env, &t, 0, word.RefIndex(t.Load(&*env.vs, 2)), 1, shape.PrivateKind.Field)
}

// `Op.GetPrivate d, o, n, f` (ECMA-262 7.3.30 PrivateGet)
GetPrivateAt(env: mut Env, fp: u64, x: &Exited): word.Value {
    pn_w := In(&*env, fp, x, 2)
    o := In(&*env, fp, x, 1)
    if !word.IsObject(o) {
        return ThrowIn(env, ErrorKind.TypeError, "Cannot read private member from non-object")
    }
    if !word.IsSymbol(pn_w) || !symbol.IsPrivateName(env.s.Cells(), word.RefIndex(pn_w)) {
        return InternalIn(env)
    }
    if slot := InlinePrivate(&*env, o, pn_w) {
        if (slot.attrs & shape.AttrAccessor) == 0 { return slot.val }
        getter := prop.PairGetter(&HeapOf(mut *env.s), slot.val)
        if word.IsUndefined(getter) {
            return ThrowIn(env, ErrorKind.TypeError, "Private accessor was defined without a getter")
        }
        return Call0(env, getter, o)
    }
    t := ReserveTopWith(env, &[o, pn_w, word.Undefined]) else {
        return word.Exc
    }
    defer Release(env, t)
    p := FindPrivateOnObj(env, word.RefIndex(t.Load(&*env.vs, 0)), word.RefIndex(t.Load(&*env.vs, 1))) else {
        return ThrowIn(env, ErrorKind.TypeError, "Cannot read private member from an object whose class did not declare it")
    }
    t.Store(mut *env.vs, 2, p.value)
    if (p.attrs & shape.AttrAccessor) != 0 {
        heap := HeapOf(mut *env.s)
        getter := prop.PairGetter(&heap, t.Load(&*env.vs, 2))
        if word.IsUndefined(getter) {
            return ThrowIn(env, ErrorKind.TypeError, "Private accessor was defined without a getter")
        }
        return Call0(env, getter, t.Load(&*env.vs, 0))
    }
    return t.Load(&*env.vs, 2)
}

// `Op.SetPrivate o, n, v, f` (ECMA-262 7.3.31 PrivateSet)
SetPrivateAt(env: mut Env, fp: u64, x: &Exited): word.Value {
    pn_w := In(&*env, fp, x, 1)
    o := In(&*env, fp, x, 0)
    v := In(&*env, fp, x, 2)
    if !word.IsObject(o) {
        return ThrowIn(env, ErrorKind.TypeError, "Cannot write private member to non-object")
    }
    if !word.IsSymbol(pn_w) || !symbol.IsPrivateName(env.s.Cells(), word.RefIndex(pn_w)) {
        return InternalIn(env)
    }
    if slot := InlinePrivate(&*env, o, pn_w) {
        if (slot.attrs & shape.AttrAccessor) != 0 {
            setter := prop.PairSetter(&HeapOf(mut *env.s), slot.val)
            if word.IsUndefined(setter) {
                return ThrowIn(env, ErrorKind.TypeError, "Private accessor was defined without a setter")
            }
            result := CallFunction(env, setter, o, &[v])
            return if word.IsSentinel(result) { result } else { word.Undefined }
        }
        if (slot.attrs & shape.AttrWritable) == 0 {
            return ThrowIn(env, ErrorKind.TypeError, "Private method is not writable")
        }
        var heap := HeapOf(mut *env.s)
        if !heap.StoreValue(slot.obj, slot.bytes, slot.off, v) { return InternalIn(env) }
        return word.Undefined
    }
    t := ReserveTopWith(env, &[o, pn_w, v, word.Undefined]) else {
        return word.Exc
    }
    defer Release(env, t)
    p := FindPrivateOnObj(env, word.RefIndex(t.Load(&*env.vs, 0)), word.RefIndex(t.Load(&*env.vs, 1))) else {
        return ThrowIn(env, ErrorKind.TypeError, "Cannot write private member to an object whose class did not declare it")
    }
    t.Store(mut *env.vs, 3, p.value)
    if (p.attrs & shape.AttrAccessor) != 0 {
        heap := HeapOf(mut *env.s)
        setter := prop.PairSetter(&heap, t.Load(&*env.vs, 3))
        if word.IsUndefined(setter) {
            return ThrowIn(env, ErrorKind.TypeError, "Private accessor was defined without a setter")
        }
        args := [t.Load(&*env.vs, 2)]
        res := CallFunction(env, setter, t.Load(&*env.vs, 0), &args)
        return if word.IsSentinel(res) { res } else { word.Undefined }
    }
    if (p.attrs & shape.AttrWritable) == 0 {
        return ThrowIn(env, ErrorKind.TypeError, "Private method is not writable")
    }
    var h := HeapOf(mut *env.s)
    key := prop.SymbolPropertyKey(prop.CellsOf(&h), word.RefIndex(t.Load(&*env.vs, 1)))
    keys := KeysOf(&h)
    _ = prop.SetOwnValue[prop.CellKeys](mut h, env.ss, &keys, word.RefIndex(t.Load(&*env.vs, 0)), key, t.Load(&*env.vs, 2)) else err {
        return Fault(env, err)
    }
    return word.Undefined
}

// `Op.HasPrivate d, o, n, f` (ECMA-262 13.10.1 `#x in o`)
HasPrivateAt(env: mut Env, fp: u64, x: &Exited): word.Value {
    pn_w := In(&*env, fp, x, 2)
    o := In(&*env, fp, x, 1)
    if !word.IsObject(o) {
        return ThrowIn(env, ErrorKind.TypeError, "Cannot use 'in' operator to search for private field in non-object")
    }
    if !word.IsSymbol(pn_w) || !symbol.IsPrivateName(env.s.Cells(), word.RefIndex(pn_w)) {
        return InternalIn(env)
    }
    return word.BoxBool(FindPrivateOnObj(env, word.RefIndex(o), word.RefIndex(pn_w)).IsSome())
}
