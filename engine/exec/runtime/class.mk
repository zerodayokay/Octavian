// Why: class evaluation and instantiation need runtime support for heritage wiring,
// super property lookup, and #private fields, methods, and accessors.
// What: InitializeInstanceElements and internal class/private-brand runtime handlers.
// How: allocates PrivateName cells and per-instance brand records on the heap and roots
// all receiver, constructor, and value references in Temps across allocations and calls.

import oct_base.bits
import oct_front.lumen
import oct_heap.cage
import oct_heap.stack
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.exotic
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

// Returns the single agent-private hidden PrivateName used to attach class metadata (`[[Fields]]`,
// `[[PrivateMethods]]`) onto class constructors invisibly to JS reflection.
GetClassMetaPrivateName(env: mut Env): word.Value {
    cached := InternalRegGetBytes(env, "__cls_meta_pn".AsBytes())
    if word.IsSentinel(cached) {
        return cached
    }
    if word.IsSymbol(cached) {
        return cached
    }
    pn := AllocPrivateName(env, env.names.empty) else {
        return word.Exc
    }
    pn_w := word.EncodeSymbolUnchecked(pn)
    t := ReserveTopWith(env, &[pn_w]) else {
        return word.Exc
    }
    defer Release(env, t)
    r := InternalRegSetBytes(env, "__cls_meta_pn".AsBytes(), t.Load(&*env.vs, 0))
    if word.IsSentinel(r) {
        return r
    }
    return t.Load(&*env.vs, 0)
}

// Reads private element keyed by PrivateName `pn_idx` on object `obj_idx`.
FindPrivateOnObj(env: mut Env, obj_idx: u32, pn_idx: u32): ?elements.Property {
    var h := HeapOf(mut *env.s)
    key := prop.SymbolPropertyKey(prop.CellsOf(&h), pn_idx)
    keys := KeysOf(&h)
    return prop.GetOwnProperty[prop.CellKeys](&h, env.ss, &keys, obj_idx, key)
}

// Adds a new private element (field or brand/method/accessor) keyed by PrivateName `pn_idx` onto `t[obj_slot]`
// with value `t[val_slot]` and `attrs` (`AttrPrivateField` or `AttrPrivateBrand`).
// Throws TypeError if already present on `obj` (ECMA-262 7.3.27 / 7.3.28).
AddPrivateOnRooted(env: mut Env, t: &Temps, obj_slot: u64, pn_idx: u32, val_slot: u64, is_brand: bool): word.Value {
    attrs := if is_brand { shape.AttrPrivateBrand } else { shape.AttrPrivateField }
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
    added := env.ss.AddPrivate(ag, sid, pn_idx, pn_hash, is_brand, false) else err {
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

// True when `val` is an internal 2-element CaptureList representing a private `[getter, setter]` pair.
IsPrivateAccessorPair(env: &Env, val: word.Value): bool {
    if !word.IsObject(val) {
        return false
    }
    return env.s.bt.CellLoadShapeId(env.s.c, word.RefIndex(val), cage.ObjectHeaderBytes) == closure.CaptureListLayout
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
    if blob.Len() < 13 {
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
    if 13 + priv_cnt * 7 + field_cnt * 11 > blob.Len() {
        return InternalIn(env)
    }

    // Temps: 0=parent, 1=ctor_proto, 2=proto_parent, 3=proto, 4=cls, 5=priv_arr, 6=fields_arr, 7=pm_arr, 8=scratch, 9=scratch2, 10=pn.
    init_cc := [In(&*env, fp, x, 2), word.Undefined, word.Undefined, word.Undefined, word.Undefined, word.Undefined, word.Undefined, word.Undefined, word.Undefined, word.Undefined, word.Undefined]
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

    // Step 6.a: Allocate all PrivateName cells and write them into the owner frame's `owner_reg`s BEFORE creating
    // constructor / field-init / private-method closures so every closure captures the live PrivateName values!
    if priv_cnt > 0 {
        parr := NewArrayIn(env)
        if word.IsSentinel(parr) {
            return parr
        }
        t.Store(mut *env.vs, 5, parr)
        for pi in 0..priv_cnt {
            at := 13 + pi * 7
            patom := bits.ReadU32LE(blob, at) else {
                return InternalIn(env)
            }
            owner_reg := ReadU16LE(blob, at + 5) else {
                return InternalIn(env)
            }
            pn := AllocPrivateName(env, patom) else {
                return word.Exc
            }
            pn_w := word.EncodeSymbolUnchecked(pn)
            t.Store(mut *env.vs, 8, pn_w)
            if owner_reg != 0xFFFF {
                env.vs.WriteReg(fp, u32(owner_reg), t.Load(&*env.vs, 8))
            }
            _ = exotic.ArraySetIndex(mut HeapOf(mut *env.s), word.RefIndex(t.Load(&*env.vs, 5)), Trunc[u32](Cast[u64](pi)), t.Load(&*env.vs, 8), true) else err {
                return Fault(env, err)
            }
        }
    }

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

    // Build instance field descriptors array (`t[6]`) in declaration order.
    fbase := 13 + priv_cnt * 7
    if field_cnt > 0 {
        farr := NewArrayIn(env)
        if word.IsSentinel(farr) {
            return farr
        }
        t.Store(mut *env.vs, 6, farr)
        for fi in 0..field_cnt {
            at := fbase + fi * 11
            fflags := blob[at]
            fatom := bits.ReadU32LE(blob, at + 1) else {
                return InternalIn(env)
            }
            fkreg := ReadU16LE(blob, at + 5) else {
                return InternalIn(env)
            }
            init_fn := bits.ReadU32LE(blob, at + 7) else {
                return InternalIn(env)
            }
            // Resolve field key: PrivateName (for private field), frame register (for computed), or static atom.
            var key_w := word.Undefined
            if (fflags & lumen.ClassElemPrivate) != 0 {
                // Match `fatom` against `privates` to obtain the exact PrivateName cell.
                for pi in 0..priv_cnt {
                    pa := bits.ReadU32LE(blob, 13 + pi * 7) else {
                        return InternalIn(env)
                    }
                    if pa == fatom {
                        var h_p := HeapOf(mut *env.s)
                        key_w = elements.GetElement(&h_p, word.RefIndex(t.Load(&*env.vs, 5)), Trunc[u32](Cast[u64](pi))) else {
                            word.Undefined
                        }
                        break
                    }
                }
            } else if (fflags & lumen.ClassElemComputed) != 0 && fkreg != 0xFFFF {
                key_w = env.vs.ReadReg(fp, u32(fkreg))
            } else if fatom != 0 && fatom != NoAtom {
                key_w = word.EncodeStringUnchecked(fatom)
            }
            t.Store(mut *env.vs, 8, key_w)
            // Instantiate initializer closure from parent frame `fp` with [[HomeObject]] = proto.
            t.Store(mut *env.vs, 9, word.Undefined)
            if init_fn != 0xFFFF_FFFF {
                ic := CreateClosureWithHome(env, fp, Reg(x, 0), init_fn, t.Load(&*env.vs, 3))
                if word.IsSentinel(ic) {
                    return ic
                }
                t.Store(mut *env.vs, 9, ic)
            }
            var h_fe := HeapOf(mut *env.s)
            var f_entry: [3]word.Value = [word.BoxInt32(i32(fflags)), t.Load(&*env.vs, 8), t.Load(&*env.vs, 9)]
            fe_cl := closure.NewCaptureList(mut h_fe, &f_entry) else err {
                return Fault(env, err)
            }
            t.Store(mut *env.vs, 8, word.EncodeObjectUnchecked(fe_cl))
            _ = exotic.ArraySetIndex(mut HeapOf(mut *env.s), word.RefIndex(t.Load(&*env.vs, 6)), Trunc[u32](Cast[u64](fi)), t.Load(&*env.vs, 8), true) else err {
                return Fault(env, err)
            }
        }
    }

    // Process optional private methods/accessors & uninitialized static private fields trailer.
    tbase := fbase + field_cnt * 11
    if tbase + 4 <= blob.Len() {
        pm_cnt := Cast[int](bits.ReadU32LE(blob, tbase) else { return InternalIn(env) })
        if tbase + 4 + pm_cnt * 9 <= blob.Len() && pm_cnt > 0 {
            pm_arr := NewArrayIn(env)
            if word.IsSentinel(pm_arr) {
                return pm_arr
            }
            t.Store(mut *env.vs, 7, pm_arr)
            var inst_pm_len: u32 = 0
            for mi in 0..pm_cnt {
                at := tbase + 4 + mi * 9
                pidx := bits.ReadU32LE(blob, at) else {
                    return InternalIn(env)
                }
                mflags := blob[at + 4]
                mfn := bits.ReadU32LE(blob, at + 5) else {
                    return InternalIn(env)
                }
                if Cast[int](pidx) >= priv_cnt || !word.IsObject(t.Load(&*env.vs, 5)) {
                    continue
                }
                pn_w := ReadArrayElemIn(env, word.RefIndex(t.Load(&*env.vs, 5)), pidx)
                if !word.IsSymbol(pn_w) {
                    continue
                }
                t.Store(mut *env.vs, 10, pn_w)
                is_static := (mflags & lumen.ClassElemStatic) != 0
                // Uninitialized static private field (`static #x;`): define directly on `cls` with `undefined`.
                if is_static && (mflags & lumen.ClassElemField) != 0 {
                    t.Store(mut *env.vs, 8, word.Undefined)
                    r := AddPrivateOnRooted(env, &t, 4, word.RefIndex(t.Load(&*env.vs, 10)), 8, false)
                    if word.IsSentinel(r) {
                        return r
                    }
                    continue
                }
                home := if is_static { t.Load(&*env.vs, 4) } else { t.Load(&*env.vs, 3) }
                mc := CreateClosureWithHome(env, fp, Reg(x, 0), mfn, home)
                if word.IsSentinel(mc) {
                    return mc
                }
                t.Store(mut *env.vs, 8, mc)
                if is_static {
                    r := InstallPrivateMethodOrAccessor(env, &t, 4, word.RefIndex(t.Load(&*env.vs, 10)), mflags, 8)
                    if word.IsSentinel(r) {
                        return r
                    }
                } else {
                    // Record instance private method/accessor in `t[7]` (`[pn_w, mflags, closure]`) for instance init.
                    var h_pm := HeapOf(mut *env.s)
                    var pm_e: [3]word.Value = [t.Load(&*env.vs, 10), word.BoxInt32(i32(mflags)), t.Load(&*env.vs, 8)]
                    pm_cl := closure.NewCaptureList(mut h_pm, &pm_e) else err {
                        return Fault(env, err)
                    }
                    t.Store(mut *env.vs, 9, word.EncodeObjectUnchecked(pm_cl))
                    _ = exotic.ArraySetIndex(mut HeapOf(mut *env.s), word.RefIndex(t.Load(&*env.vs, 7)), inst_pm_len, t.Load(&*env.vs, 9), true) else err {
                        return Fault(env, err)
                    }
                    inst_pm_len = inst_pm_len +% 1
                }
            }
            if inst_pm_len == 0 {
                t.Store(mut *env.vs, 7, word.Undefined)
            }
        }
    }

    // Attach `[inst_fields_arr, inst_priv_methods_arr]` metadata onto `cls` via hidden PrivateName if non-empty.
    if word.IsObject(t.Load(&*env.vs, 6)) || word.IsObject(t.Load(&*env.vs, 7)) {
        meta_pn := GetClassMetaPrivateName(env)
        if word.IsSentinel(meta_pn) {
            return meta_pn
        }
        t.Store(mut *env.vs, 9, meta_pn)
        var h_m := HeapOf(mut *env.s)
        var meta_pair: [2]word.Value = [t.Load(&*env.vs, 6), t.Load(&*env.vs, 7)]
        mcl := closure.NewCaptureList(mut h_m, &meta_pair) else err {
            return Fault(env, err)
        }
        t.Store(mut *env.vs, 8, word.EncodeObjectUnchecked(mcl))
        ar := AddPrivateOnRooted(env, &t, 4, word.RefIndex(t.Load(&*env.vs, 9)), 8, true)
        if word.IsSentinel(ar) {
            return ar
        }
    }
    return t.Load(&*env.vs, 4)
}

ReadArrayElemIn(env: mut Env, arr_idx: u32, i: u32): word.Value {
    var h := HeapOf(mut *env.s)
    return elements.GetElement(&h, arr_idx, i) else {
        word.Undefined
    }
}

// Installs a private method or getter/setter half onto `t[obj_slot]` at `pn_idx`, merging getter + setter
// into a single 2-element `CaptureList` `[getter, setter]` when both halves exist.
InstallPrivateMethodOrAccessor(env: mut Env, t: &Temps, obj_slot: u64, pn_idx: u32, mflags: u8, fn_slot: u64): word.Value {
    is_get := (mflags & lumen.ClassElemGetter) != 0
    is_set := (mflags & lumen.ClassElemSetter) != 0
    if !is_get && !is_set {
        return AddPrivateOnRooted(env, t, obj_slot, pn_idx, fn_slot, true)
    }
    // Check if the other accessor half is already installed as a CaptureList pair.
    if existing := FindPrivateOnObj(env, word.RefIndex(t.Load(&*env.vs, obj_slot)), pn_idx) {
        if IsPrivateAccessorPair(&*env, existing.value) {
            pair_idx := word.RefIndex(existing.value)
            var h := HeapOf(mut *env.s)
            old_g := closure.LoadCaptureListAt(&h, pair_idx, 2, 0)
            old_s := closure.LoadCaptureListAt(&h, pair_idx, 2, 1)
            var next_pair: [2]word.Value = [
                if is_get { t.Load(&*env.vs, fn_slot) } else { old_g },
                if is_set { t.Load(&*env.vs, fn_slot) } else { old_s },
            ]
            new_cl := closure.NewCaptureList(mut h, &next_pair) else err {
                return Fault(env, err)
            }
            key := prop.SymbolPropertyKey(prop.CellsOf(&h), pn_idx)
            keys := KeysOf(&h)
            _ = prop.SetOwnValue[prop.CellKeys](mut h, env.ss, &keys, word.RefIndex(t.Load(&*env.vs, obj_slot)), key, word.EncodeObjectUnchecked(new_cl)) else err {
                return Fault(env, err)
            }
            return word.Undefined
        }
        return ThrowIn(env, ErrorKind.TypeError, "Cannot initialize private element twice on the same object")
    }
    var h2 := HeapOf(mut *env.s)
    var pair: [2]word.Value = [
        if is_get { t.Load(&*env.vs, fn_slot) } else { word.Undefined },
        if is_set { t.Load(&*env.vs, fn_slot) } else { word.Undefined },
    ]
    cl := closure.NewCaptureList(mut h2, &pair) else err {
        return Fault(env, err)
    }
    init_pt := [word.EncodeObjectUnchecked(cl)]
    pt := ReserveTopWith(env, &init_pt) else {
        return word.Exc
    }
    defer Release(env, pt)
    // Add pair under `pn_idx` using a temporary slot holding the CaptureList.
    t.Store(mut *env.vs, fn_slot, pt.Load(&*env.vs, 0))
    return AddPrivateOnRooted(env, t, obj_slot, pn_idx, fn_slot, true)
}

// ECMA-262 7.3.33 InitializeInstanceElements (sec-initializeinstanceelements)
/// Installs private methods/accessors and runs instance field initializers (public & private) on `t[obj_slot]` for
/// class constructor `t[ctor_slot]`.
export InitializeInstanceElements(env: mut Env, t: &Temps, obj_slot: u64, ctor_slot: u64): word.Value {
    ctor_w := t.Load(&*env.vs, ctor_slot)
    if !word.IsObject(ctor_w) {
        return word.Undefined
    }
    meta_pn := GetClassMetaPrivateName(env)
    if word.IsSentinel(meta_pn) {
        return meta_pn
    }
    mp := FindPrivateOnObj(env, word.RefIndex(t.Load(&*env.vs, ctor_slot)), word.RefIndex(meta_pn)) else {
        return word.Undefined
    }
    if !IsPrivateAccessorPair(&*env, mp.value) {
        return word.Undefined
    }
    meta_idx := word.RefIndex(mp.value)
    // Temps: 0=fields_arr, 1=pm_arr, 2=entry, 3=key_or_fn, 4=val_or_pn, 5=obj_copy.
    it := ReserveTop(env, 6) else {
        return word.Exc
    }
    defer Release(env, it)
    it.Store(mut *env.vs, 0, CaptureListAtIn(&*env, meta_idx, 2, 0))
    it.Store(mut *env.vs, 1, CaptureListAtIn(&*env, meta_idx, 2, 1))
    // 1. Install instance private methods & accessors first (7.3.34 step 2).
    if word.IsObject(it.Load(&*env.vs, 1)) {
        pm_len := ArrayLenIn(env, word.RefIndex(it.Load(&*env.vs, 1)))
        var i: u32 = 0
        for i < pm_len {
            ent := ReadArrayElemIn(env, word.RefIndex(it.Load(&*env.vs, 1)), i)
            if word.IsObject(ent) {
                it.Store(mut *env.vs, 2, ent)
                it.Store(mut *env.vs, 4, CaptureListAtIn(&*env, word.RefIndex(it.Load(&*env.vs, 2)), 3, 0))
                mf_w := CaptureListAtIn(&*env, word.RefIndex(it.Load(&*env.vs, 2)), 3, 1)
                mflags := Trunc[u8](Cast[u32](word.UnboxInt32(mf_w)))
                it.Store(mut *env.vs, 3, CaptureListAtIn(&*env, word.RefIndex(it.Load(&*env.vs, 2)), 3, 2))
                it.Store(mut *env.vs, 5, t.Load(&*env.vs, obj_slot))
                ir := InstallPrivateMethodOrAccessor(env, &it, 5, word.RefIndex(it.Load(&*env.vs, 4)), mflags, 3)
                if word.IsSentinel(ir) {
                    return ir
                }
            }
            i = i +% 1
        }
    }
    // 2. Define instance fields in declaration order (7.3.34 step 3 -> DefineField).
    if word.IsObject(it.Load(&*env.vs, 0)) {
        f_len := ArrayLenIn(env, word.RefIndex(it.Load(&*env.vs, 0)))
        var i: u32 = 0
        for i < f_len {
            ent := ReadArrayElemIn(env, word.RefIndex(it.Load(&*env.vs, 0)), i)
            if word.IsObject(ent) {
                it.Store(mut *env.vs, 2, ent)
                ff_w := CaptureListAtIn(&*env, word.RefIndex(it.Load(&*env.vs, 2)), 3, 0)
                fflags := Trunc[u8](Cast[u32](word.UnboxInt32(ff_w)))
                it.Store(mut *env.vs, 3, CaptureListAtIn(&*env, word.RefIndex(it.Load(&*env.vs, 2)), 3, 1))
                it.Store(mut *env.vs, 4, CaptureListAtIn(&*env, word.RefIndex(it.Load(&*env.vs, 2)), 3, 2))
                is_priv := (fflags & lumen.ClassElemPrivate) != 0
                if word.IsObject(it.Load(&*env.vs, 4)) {
                    // 7.3.33 DefineField. A computed field initializer uses
                    // the original property key to name anonymous definitions.
                    res := if (fflags & lumen.ClassElemComputed) != 0 {
                        Call(env, it.Load(&*env.vs, 4), t.Load(&*env.vs, obj_slot), &[it.Load(&*env.vs, 3)])
                    } else {
                        Call0(env, it.Load(&*env.vs, 4), t.Load(&*env.vs, obj_slot))
                    }
                    if word.IsSentinel(res) {
                        return res
                    }
                    it.Store(mut *env.vs, 4, res)
                    // Private field initializers already emitted `DefinePrivate` inside their FieldInit closure!
                    if !is_priv {
                        def := GenericDefineKeyed(env, t.Load(&*env.vs, obj_slot), it.Load(&*env.vs, 3), it.Load(&*env.vs, 4))
                        if word.IsSentinel(def) {
                            return def
                        }
                    }
                } else {
                    it.Store(mut *env.vs, 4, word.Undefined)
                    if is_priv {
                        if word.IsSymbol(it.Load(&*env.vs, 3)) {
                            it.Store(mut *env.vs, 5, t.Load(&*env.vs, obj_slot))
                            ar := AddPrivateOnRooted(env, &it, 5, word.RefIndex(it.Load(&*env.vs, 3)), 4, false)
                            if word.IsSentinel(ar) {
                                return ar
                            }
                        }
                    } else {
                        def := GenericDefineKeyed(env, t.Load(&*env.vs, obj_slot), it.Load(&*env.vs, 3), word.Undefined)
                        if word.IsSentinel(def) {
                            return def
                        }
                    }
                }
            }
            i = i +% 1
        }
    }
    return word.Undefined
}

ArrayLenIn(env: mut Env, arr_idx: u32): u32 {
    var h := HeapOf(mut *env.s)
    return elements.ArrayLength(&h, arr_idx)
}

// ECMA-262 13.3.7.1 SuperCall (`Op.SuperCall d, args, f` and `Op.SuperCallSpread d, arr, f`).
SuperCallAt(env: mut Env, fp: u64, pc: u32, x: &Exited, is_spread: bool): Resume {
    callee := env.vs.ReadFrameCell(fp, stack.CellCallee)
    new_target := env.vs.ReadFrameCell(fp, stack.CellNewTarget)
    if !word.IsObject(callee) {
        return Resume(fp: fp, pc: pc, raise: InternalIn(env))
    }
    RayRt.Cov(&*env.s.agent_cx, CovConstruct)
    var sc := env.scratch.Sub() else {
        return Resume(fp: fp, pc: pc, raise: InternalIn(env))
    }
    defer sc.Free()
    var args := List[word.Value].New(&sc)
    defer {
        _ = args.Done()
    }
    // Temps: 0=callee, 1=new_target, 2=super_ctor, 3=result.
    t := ReserveTopWith(env, &[callee, new_target, word.Undefined, word.Undefined]) else {
        return Resume(fp: fp, pc: pc, raise: word.Exc)
    }
    defer Release(env, t)
    // 1. Evaluate argument list first (spec order: arguments before GetSuperConstructor check? Actually 13.3.7.1
    // evaluates args at step 3, then checks IsConstructor(func) at step 4!).
    if is_spread {
        rd := ReadSpreadArgs(env, In(&*env, fp, x, 1), mut args)
        if word.IsSentinel(rd) {
            return Resume(fp: fp, pc: pc, raise: rd)
        }
    } else {
        o := x.ins.operands[1]
        first := Trunc[u32](o.val)
        cnt := Cast[int](o.count)
        for j in 0..cnt {
            args.Push(env.vs.ReadReg(fp, first +% Trunc[u32](Cast[u64](j)))) else {
                return Resume(fp: fp, pc: pc, raise: Fault(env, OutOfMemory))
            }
        }
    }
    // Root evaluated argument values across GetPrototypeOf (which may invoke a Proxy trap and GC!).
    at := ReserveTopWith(env, args.Items()) else {
        return Resume(fp: fp, pc: pc, raise: word.Exc)
    }
    defer Release(env, at)
    super_ctor := GetPrototypeOf(env, word.RefIndex(t.Load(&*env.vs, 0)))
    if word.IsSentinel(super_ctor) {
        return Resume(fp: fp, pc: pc, raise: super_ctor)
    }
    t.Store(mut *env.vs, 2, super_ctor)
    if !IsConstructor(env, t.Load(&*env.vs, 2)) {
        return Resume(fp: fp, pc: pc, raise: ThrowIn(env, ErrorKind.TypeError, "Super constructor is not a constructor"))
    }
    var rargs := List[word.Value].New(&sc)
    defer {
        _ = rargs.Done()
    }
    for j in 0..args.Len() {
        rargs.Push(at.Load(&*env.vs, Cast[u64](j))) else {
            return Resume(fp: fp, pc: pc, raise: Fault(env, OutOfMemory))
        }
    }
    res := Construct(env, t.Load(&*env.vs, 2), rargs.Items(), t.Load(&*env.vs, 1))
    if word.IsSentinel(res) {
        return Resume(fp: fp, pc: pc, raise: res)
    }
    t.Store(mut *env.vs, 3, res)
    // 13.3.7.1 step 7: InitializeInstanceElements(result, activeFunction) after super() returns!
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
    this_v := env.vs.ReadReg(fp, 0)
    if closure.IsTdz(this_v) {
        return ThrowIn(env, ErrorKind.ReferenceError, "Must call super constructor in derived class before accessing 'this'")
    }
    callee := env.vs.ReadFrameCell(fp, stack.CellCallee)
    if !word.IsObject(callee) {
        return InternalIn(env)
    }
    var home := ReadHomeObjectIn(&*env, word.RefIndex(callee))
    if !word.IsObject(home) {
        // Static initialization blocks and static field initializers have `[[HomeObject]] = C` (`this`).
        if img := FrameImage(&*env.code, &*env.vs, fp) {
            if info := lumen.ImageFunction(img.Bytes()) {
                if info.kind == lumen.FunctionKind.StaticBlock || info.kind == lumen.FunctionKind.FieldInit {
                    home = env.vs.ReadReg(fp, 0)
                }
            }
        }
    }
    if !word.IsObject(home) {
        return InternalIn(env)
    }
    bv := GetPrototypeOf(env, word.RefIndex(home))
    if word.IsSentinel(bv) {
        return bv
    }
    if word.IsNull(bv) || word.IsUndefined(bv) {
        return ThrowIn(env, ErrorKind.TypeError, "Cannot read properties of null (reading super property)")
    }
    return bv
}

ReadHomeObjectIn(env: &Env, f_idx: u32): word.Value {
    return env.s.bt.CellLoadValue(env.s.c, f_idx, closure.OffFirstCapture, closure.OffHomeObject)
}

// `Op.GetSuper d, k, f`
GetSuperAt(env: mut Env, fp: u64, x: &Exited): word.Value {
    if x.k == NoAtom {
        return InternalIn(env)
    }
    bv := SuperBaseObject(env, fp)
    if word.IsSentinel(bv) {
        return bv
    }
    return GetProperty(env, word.RefIndex(bv), prop.AtomPropertyKey(env.s.Cells(), x.k), env.vs.ReadReg(fp, 0))
}

// `Op.SetSuper k, v, f`
SetSuperAt(env: mut Env, fp: u64, x: &Exited): word.Value {
    if x.k == NoAtom {
        return InternalIn(env)
    }
    val := In(&*env, fp, x, 1)
    t := ReserveTopWith(env, &[val, word.Undefined]) else {
        return word.Exc
    }
    defer Release(env, t)
    bv := SuperBaseObject(env, fp)
    if word.IsSentinel(bv) {
        return bv
    }
    t.Store(mut *env.vs, 1, bv)
    r := SetProperty(env, word.RefIndex(t.Load(&*env.vs, 1)), prop.AtomPropertyKey(env.s.Cells(), x.k), t.Load(&*env.vs, 0), env.vs.ReadReg(fp, 0))
    if word.IsSentinel(r) {
        return r
    }
    if r == word.False && x.strict {
        return ThrowIn(env, ErrorKind.TypeError, "Cannot assign to read only property of super")
    }
    return word.Undefined
}

// `Op.GetSuperKeyed d, key, f`
GetSuperKeyedAt(env: mut Env, fp: u64, x: &Exited): word.Value {
    key_v := In(&*env, fp, x, 1)
    t := ReserveTopWith(env, &[key_v, word.Undefined]) else {
        return word.Exc
    }
    defer Release(env, t)
    pk := ToPropertyKey(env, t.Load(&*env.vs, 0))
    if word.IsSentinel(pk) {
        return pk
    }
    t.Store(mut *env.vs, 0, pk)
    bv := SuperBaseObject(env, fp)
    if word.IsSentinel(bv) {
        return bv
    }
    t.Store(mut *env.vs, 1, bv)
    k := KeyOf(env, t.Load(&*env.vs, 0)) else err {
        return Fault(env, err)
    }
    return GetProperty(env, word.RefIndex(t.Load(&*env.vs, 1)), k, env.vs.ReadReg(fp, 0))
}

// `Op.SetSuperKeyed key, v, f`
SetSuperKeyedAt(env: mut Env, fp: u64, x: &Exited): word.Value {
    key_v := In(&*env, fp, x, 0)
    val := In(&*env, fp, x, 1)
    t := ReserveTopWith(env, &[key_v, val, word.Undefined]) else {
        return word.Exc
    }
    defer Release(env, t)
    pk := ToPropertyKey(env, t.Load(&*env.vs, 0))
    if word.IsSentinel(pk) {
        return pk
    }
    t.Store(mut *env.vs, 0, pk)
    bv := SuperBaseObject(env, fp)
    if word.IsSentinel(bv) {
        return bv
    }
    t.Store(mut *env.vs, 2, bv)
    k := KeyOf(env, t.Load(&*env.vs, 0)) else err {
        return Fault(env, err)
    }
    r := SetProperty(env, word.RefIndex(t.Load(&*env.vs, 2)), k, t.Load(&*env.vs, 1), env.vs.ReadReg(fp, 0))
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
    return AddPrivateOnRooted(env, &t, 0, word.RefIndex(t.Load(&*env.vs, 2)), 1, false)
}

// `Op.GetPrivate d, o, n, f` (ECMA-262 7.3.30 PrivateGet)
GetPrivateAt(env: mut Env, fp: u64, x: &Exited): word.Value {
    pn_w := LdCaptureAt(env, fp, Reg(x, 2))
    o := In(&*env, fp, x, 1)
    if !word.IsObject(o) {
        return ThrowIn(env, ErrorKind.TypeError, "Cannot read private member from non-object")
    }
    if !word.IsSymbol(pn_w) {
        return InternalIn(env)
    }
    t := ReserveTopWith(env, &[o, pn_w, word.Undefined]) else {
        return word.Exc
    }
    defer Release(env, t)
    p := FindPrivateOnObj(env, word.RefIndex(t.Load(&*env.vs, 0)), word.RefIndex(t.Load(&*env.vs, 1))) else {
        return ThrowIn(env, ErrorKind.TypeError, "Cannot read private member from an object whose class did not declare it")
    }
    t.Store(mut *env.vs, 2, p.value)
    if IsPrivateAccessorPair(&*env, t.Load(&*env.vs, 2)) {
        getter := CaptureListAtIn(&*env, word.RefIndex(t.Load(&*env.vs, 2)), 2, 0)
        if word.IsUndefined(getter) {
            return ThrowIn(env, ErrorKind.TypeError, "Private accessor was defined without a getter")
        }
        return Call0(env, getter, t.Load(&*env.vs, 0))
    }
    return t.Load(&*env.vs, 2)
}

// `Op.SetPrivate o, n, v, f` (ECMA-262 7.3.31 PrivateSet)
SetPrivateAt(env: mut Env, fp: u64, x: &Exited): word.Value {
    pn_w := LdCaptureAt(env, fp, Reg(x, 1))
    o := In(&*env, fp, x, 0)
    v := In(&*env, fp, x, 2)
    if !word.IsObject(o) {
        return ThrowIn(env, ErrorKind.TypeError, "Cannot write private member to non-object")
    }
    if !word.IsSymbol(pn_w) {
        return InternalIn(env)
    }
    t := ReserveTopWith(env, &[o, pn_w, v, word.Undefined]) else {
        return word.Exc
    }
    defer Release(env, t)
    p := FindPrivateOnObj(env, word.RefIndex(t.Load(&*env.vs, 0)), word.RefIndex(t.Load(&*env.vs, 1))) else {
        return ThrowIn(env, ErrorKind.TypeError, "Cannot write private member to an object whose class did not declare it")
    }
    t.Store(mut *env.vs, 3, p.value)
    if IsPrivateAccessorPair(&*env, t.Load(&*env.vs, 3)) {
        setter := CaptureListAtIn(&*env, word.RefIndex(t.Load(&*env.vs, 3)), 2, 1)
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
    pn_w := LdCaptureAt(env, fp, Reg(x, 2))
    o := In(&*env, fp, x, 1)
    if !word.IsObject(o) {
        return ThrowIn(env, ErrorKind.TypeError, "Cannot use 'in' operator to search for private field in non-object")
    }
    if !word.IsSymbol(pn_w) {
        return InternalIn(env)
    }
    return word.BoxBool(FindPrivateOnObj(env, word.RefIndex(o), word.RefIndex(pn_w)).IsSome())
}
