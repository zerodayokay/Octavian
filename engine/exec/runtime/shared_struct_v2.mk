// Why: v2 StructBlueprint trailers add inheritance (`extends`), computed property keys,
// and per-field initializers to shared struct declarations.
// What: internal helpers CreateSharedStructV2, ApplySharedStructInits,
// SharedStructInitsOfCtor, and InternStringToPublicAtom.
// How: decodes v2 blueprint trailers, interns computed keys into public atoms, binds
// initializer arrays to constructor captures, and applies defaults at instantiation.

import oct_base.bits
import oct_heap.cage
import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.exotic
import oct_object.realm
import oct_object.shape
import oct_object.value
import std.atomic

// Reads an unsigned little-endian u16 from `b[at..at+2]`.
ReadU16LE(b: []u8, at: int): ?u16 {
    if at < 0 || at + 2 > b.Len() {
        return none
    }
    return some(u16(b[at]) | (u16(b[at + 1]) << 8))
}

// Applies published v2 field initializers from `init_list` (`CaptureList`) to newly allocated SharedStruct `obj`.
ApplySharedStructInits(env: mut Env, obj: u32, sz: u64, prop_count: u32, init_list: u32) {
    n := CaptureListLenIn(&*env, init_list)
    var i: u32 = 0
    for i < n && i < prop_count {
        iv := CaptureListAtIn(&*env, init_list, n, i)
        if iv != word.Hole {
            if word.IsReference(iv) {
                // release; pairs with acquire loads of shared struct fields by sibling agents
                atomic.Fence(atomic.Release)
            }
            _ = env.s.c.StoreAlignedWordRelaxed(obj, sz, exotic.SharedStructFieldOffset(i), iv)
        }
        i = i +% 1
    }
}

CaptureListLenIn(env: &Env, list: u32): u32 {
    return env.s.bt.CellLoadRef32(env.s.c, list, closure.OffCaptureListWords, closure.OffCaptureListCount)
}

CaptureListAtIn(env: &Env, list: u32, n: u32, i: u32): word.Value {
    return env.s.bt.CellLoadValue(env.s.c, list, closure.CaptureListBytes(n), closure.OffCaptureListWords +% (u64(i) << 3))
}

// Returns capture 2 (`CaptureList` of published field initializers) of a v2 SharedStruct constructor, if present.
SharedStructInitsOfCtor(env: &Env, ctor: word.Value): ?u32 {
    if !word.IsObject(ctor) {
        return none
    }
    idx := word.RefIndex(ctor)
    sid := env.s.bt.CellLoadShapeId(env.s.c, idx, cage.ObjectHeaderBytes)
    if sid < trusted.FirstDynamicShapeId {
        return none
    }
    rec := env.ss.GetShape(sid)
    if u32(rec.internal_words) != closure.FunctionInternalWords(3) {
        return none
    }
    sz := closure.FunctionCellSize(3, u32(rec.inline_cap))
    w := env.s.bt.CellLoadValue(env.s.c, idx, sz, closure.CaptureOffset(2))
    if !word.IsObject(w) {
        return none
    }
    return some(word.RefIndex(w))
}

// Interns JS string `str_val` as a cluster-public atom, or throws on non-string / OOM.
InternStringToPublicAtom(env: mut Env, str_val: word.Value): ?u32 {
    if !word.IsString(str_val) {
        _ = ThrowIn(env, ErrorKind.TypeError, "shared struct field key must be a string")
        return none
    }
    atom := env.s.Intern(env.atoms, word.RefIndex(str_val)) else {
        _ = Fault(env, OutOfMemory)
        return none
    }
    return some(atom)
}

// Evaluates a v2 `StructBlueprint` (`blob[4] & 0x02`) with register trailer (`extends`, computed keys, field initializers).
CreateSharedStructV2(
    env: mut Env,
    fp: u64,
    blob: []u8,
    eval_token: u64,
): word.Value {
    _ = eval_token
    if !env.jobs.ExperimentalStructs() {
        return ThrowIn(env, ErrorKind.TypeError, "shared struct requires experimental_structs")
    }
    if blob.Len() < 7 || ((blob.Len() - 7) % 9) != 0 {
        return InternalIn(env)
    }
    name_atom := bits.ReadU32LE(blob, 0) else {
        return InternalIn(env)
    }
    if name_atom != 0 && !IsPublicAtom(&*env, name_atom) {
        return InternalIn(env)
    }
    has_super := (blob[4] & 0x01) != 0
    own_count := (blob.Len() - 7) / 9
    trailer_at := 5 + own_count * 5
    sup_reg := ReadU16LE(blob, trailer_at) else {
        return InternalIn(env)
    }
    super_ctor := if sup_reg != 0xFFFF { env.vs.ReadReg(fp, u32(sup_reg)) } else { word.Undefined }

    // Temps: 0=super_ctor/result, 1=init_arr (rooted), 2=scratch_val.
    t := ReserveTopWith(env, [super_ctor, word.Undefined, word.Undefined][..]) else {
        return word.Exc
    }
    defer Release(env, t)
    init_arr := NewArrayIn(env)
    if word.IsSentinel(init_arr) {
        return init_arr
    }
    t.Store(mut *env.vs, 1, init_arr)

    var sc := env.scratch.Sub() else {
        return InternalIn(env)
    }
    defer sc.Free()
    var field_keys := List[u32].New(&sc)
    defer {
        _ = field_keys.Done()
    }
    var has_any_init := false

    if has_super {
        super_sid := SharedStructShapeOfCtor(&*env, t.Load(&*env.vs, 0)) else {
            return ThrowIn(env, ErrorKind.TypeError, "shared struct can only extend a shared struct")
        }
        srec := env.ss.GetShape(super_sid)
        var si: u32 = 0
        for si < u32(srec.prop_count) {
            d := srec.descriptors.At(si)
            field_keys.Push(shape.DescriptorKey(d)) else {
                return InternalIn(env)
            }
            var init_v := word.Hole
            if sup_inits := SharedStructInitsOfCtor(&*env, t.Load(&*env.vs, 0)) {
                var h_sup := HeapOf(mut *env.s)
                n_sup := closure.CaptureListLen(&h_sup, sup_inits)
                if si < n_sup {
                    init_v = closure.LoadCaptureListAt(&h_sup, sup_inits, n_sup, si)
                    if init_v != word.Hole {
                        has_any_init = true
                    }
                }
            }
            t.Store(mut *env.vs, 2, init_v)
            _ = exotic.ArraySetIndex(mut HeapOf(mut *env.s), word.RefIndex(t.Load(&*env.vs, 1)), si, t.Load(&*env.vs, 2), true) else err {
                return Fault(env, err)
            }
            si = si +% 1
        }
    }

    for i in 0..own_count {
        base := 5 + i * 5
        fflags := blob[base]
        kreg := ReadU16LE(blob, trailer_at + 2 + i * 4) else {
            return InternalIn(env)
        }
        ireg := ReadU16LE(blob, trailer_at + 4 + i * 4) else {
            return InternalIn(env)
        }
        var fatom: u32 = 0
        if (fflags & 1) != 0 {
            if kreg == 0xFFFF {
                return InternalIn(env)
            }
            pk := ToPropertyKey(env, env.vs.ReadReg(fp, u32(kreg)))
            if word.IsSentinel(pk) {
                return pk
            }
            t.Store(mut *env.vs, 2, pk)
            fatom = InternStringToPublicAtom(env, t.Load(&*env.vs, 2)) else {
                return word.Exc
            }
        } else {
            fatom = bits.ReadU32LE(blob, base + 1) else {
                return InternalIn(env)
            }
            if fatom == 0 || !IsPublicAtom(&*env, fatom) {
                return InternalIn(env)
            }
        }
        for existing in field_keys.Items() {
            if existing == fatom {
                return ThrowIn(env, ErrorKind.SyntaxError, "duplicate shared struct field")
            }
        }
        slot_i := Trunc[u32](Cast[u64](field_keys.Items().Len()))
        field_keys.Push(fatom) else {
            return InternalIn(env)
        }
        var init_v := word.Hole
        if (fflags & 2) != 0 && ireg != 0xFFFF {
            has_any_init = true
            raw_iv := env.vs.ReadReg(fp, u32(ireg))
            t.Store(mut *env.vs, 2, raw_iv)
            pub_iv := PublishSharedFieldValue(env, t.Load(&*env.vs, 2)) else {
                return word.Exc
            }
            t.Store(mut *env.vs, 2, pub_iv)
            if !exotic.IsAllowedSharedFieldValue(env.s.c, &*env.s.bt, env.ss.Table(), t.Load(&*env.vs, 2)) {
                return ThrowIn(env, ErrorKind.TypeError, "disallowed value for shared struct field")
            }
            init_v = t.Load(&*env.vs, 2)
        }
        t.Store(mut *env.vs, 2, init_v)
        _ = exotic.ArraySetIndex(mut HeapOf(mut *env.s), word.RefIndex(t.Load(&*env.vs, 1)), slot_i, t.Load(&*env.vs, 2), true) else err {
            return Fault(env, err)
        }
    }

    if field_keys.Items().Len() > Cast[int](shape.MaxInlineCap) {
        return ThrowIn(env, ErrorKind.RangeError, "shared struct exceeds maximum field count")
    }

    field_attrs := shape.AttrWritable | shape.AttrEnumerable
    // Key by exact descriptor list since computed keys may vary per evaluation.
    shape_id := env.ss.CreateSharedStructShape(0, word.Null, field_keys.Items(), field_attrs) else err {
        return Fault(env, err)
    }

    cap_cnt: u32 = if has_any_init { 3 } else { 2 }
    if has_any_init {
        n_total := field_keys.Items().Len()
        vals := sc.Slice[word.Value](n_total) else {
            return Fault(env, OutOfMemory)
        }
        var h_r := HeapOf(mut *env.s)
        for j in 0..n_total {
            vals[j] = elements.GetElement(&h_r, word.RefIndex(t.Load(&*env.vs, 1)), Trunc[u32](Cast[u64](j))) else {
                word.Hole
            }
        }
        var h_cl := HeapOf(mut *env.s)
        cl_idx := closure.NewCaptureList(mut h_cl, vals[..]) else err {
            return Fault(env, err)
        }
        t.Store(mut *env.vs, 2, word.EncodeObjectUnchecked(cl_idx))
    }

    proto := realm.EncodeIntrinsicProto(realm.IntrinsicId.FunctionProto)
    root := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceFunction, proto, 3, Trunc[u8](closure.FunctionInternalWords(cap_cnt)), env.realm.Subspace(), 0)) else err {
        return Fault(env, err)
    }
    with_len := env.ss.AddDataProperty(root, env.names.length, shape.AttrConfigurable) else err {
        return Fault(env, err)
    }
    with_name := env.ss.AddDataProperty(with_len, env.names.name, shape.AttrConfigurable) else err {
        return Fault(env, err)
    }
    ctor_sid := env.ss.AddDataProperty(with_name, env.names.prototype, 0) else err {
        return Fault(env, err)
    }
    rec := env.ss.GetShape(ctor_sid)
    var h := HeapOf(mut *env.s)
    var caps3: [3]word.Value = [word.BoxInt32(SharedStructCtorTag), value.FromNumber(f64(shape_id)), t.Load(&*env.vs, 2)]
    f := closure.NewFunction(mut h, ctor_sid, &rec, env.natives.ScopeIndex(), word.Undefined, caps3[0..Cast[int](cap_cnt)]) else err {
        return Fault(env, err)
    }
    t.Store(mut *env.vs, 0, word.EncodeObjectUnchecked(f))
    words := u32(rec.internal_words)
    sz := closure.FunctionCellSize(cap_cnt, u32(rec.inline_cap))
    if !h.InitValue(word.RefIndex(t.Load(&*env.vs, 0)), sz, cell.InlineSlotOffset(words, 0), word.BoxInt32(0)) {
        return InternalIn(env)
    }
    name_w := if name_atom != 0 { word.EncodeStringUnchecked(name_atom) } else { word.EncodeStringUnchecked(env.names.empty) }
    if !h.InitValue(word.RefIndex(t.Load(&*env.vs, 0)), sz, cell.InlineSlotOffset(words, 1), name_w) {
        return InternalIn(env)
    }
    if !h.InitValue(word.RefIndex(t.Load(&*env.vs, 0)), sz, cell.InlineSlotOffset(words, 2), word.Null) {
        return InternalIn(env)
    }
    return t.Load(&*env.vs, 0)
}
