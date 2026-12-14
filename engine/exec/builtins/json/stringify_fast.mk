import oct_heap.cage
import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import oct_object.elements
import oct_object.realm
import oct_object.shape
import oct_object.string
import oct_object.symbol
import runtime

// Zero-allocation `JSON.stringify` fast-path traversal (`FastSerializeTop`, cached `CleanShapeMeta` compact/general
// object serializers, and specialized packed Ref32/Int32 array loops); state & cache helpers live in
// `stringify_fast_state.mk`.

/// Top-level fast entry: serializes `v` directly into `out`, returning `Omitted` for top-level `undefined`/`Symbol`.
FastSerializeTop(rc: &FastReadCtx, out: mut JsonBuf, s: mut FastState, v: word.Value): FastOutcome {
    hi := Trunc[u32](v >> 32)
    if v == word.Undefined || hi == word.HiSymbol {
        return FastOutcome.Omitted
    }
    if hi == word.HiBigInt {
        return FastOutcome.Bail
    }
    return FastEmitValue(rc, out, s, v)
}

/// Serializes any JS value `v` that is already known not to be `undefined`/`Symbol`/`BigInt`.
FastEmitValue(rc: &FastReadCtx, out: mut JsonBuf, s: mut FastState, v: word.Value): FastOutcome {
    hi := Trunc[u32](v >> 32)
    if hi == word.HiInt32 {
        out.AppendInt32(Trunc[i32](Trunc[u32](v))) else {
            return FastOutcome.Oom
        }
        return FastOutcome.Ok
    }
    if hi == word.HiString {
        QuoteStringFast(out, rc.c, rc.bt, Trunc[u32](v)) else {
            return FastOutcome.Oom
        }
        return FastOutcome.Ok
    }
    if v == word.True {
        out.AppendTrue() else {
            return FastOutcome.Oom
        }
        return FastOutcome.Ok
    }
    if v == word.False {
        out.AppendFalse() else {
            return FastOutcome.Oom
        }
        return FastOutcome.Ok
    }
    if v == word.Null {
        out.AppendNull() else {
            return FastOutcome.Oom
        }
        return FastOutcome.Ok
    }
    if v < word.DoubleLimit {
        out.AppendDouble(f64.FromBits(v)) else {
            return FastOutcome.Oom
        }
        return FastOutcome.Ok
    }
    if hi == word.HiObject {
        return FastSerializeObjOrArr(rc, out, s, Trunc[u32](v))
    }
    return FastOutcome.Bail
}

/// Dispatches a JS object cell `obj` using a single `ReadCell` header validation + 2-way clean-shape hit check.
FastSerializeObjOrArr(rc: &FastReadCtx, out: mut JsonBuf, s: mut FastState, obj: u32): FastOutcome {
    c := rc.c
    bt := rc.bt
    r0 := bt.ReadCell(c, obj, cage.ObjectHeaderBytes) else {
        return FastOutcome.Bail
    }
    sid := r0.U32(0)
    // Member writers can emit a key speculatively. A callable bails here
    // and the caller discards that output before invoking any user code.
    if meta := s.LookupCleanMeta(sid) {
        return FastSerializeCleanObject(rc, out, s, obj, &r0, meta)
    }
    rec := rc.ss.GetShape(sid)
    if (rec.flags & (shape.ShapeFlagDictionary | shape.ShapeFlagExoticGet | shape.ShapeFlagCallable)) != 0 {
        return FastOutcome.Bail
    }
    if rec.instance_type == cell.InstanceOrdinary {
        return FastSerializeObjectCheck(rc, out, s, obj, sid, &r0, &rec)
    }
    if rec.instance_type == cell.InstanceArray {
        return FastSerializeArray(rc, out, s, obj, sid, &r0, &rec)
    }
    return FastOutcome.Bail
}

/// Validates a non-cached ordinary object's prototype, `RawJson`, `toJSON`, and descriptors, caching clean shapes.
FastSerializeObjectCheck(
    rc: &FastReadCtx,
    out: mut JsonBuf,
    s: mut FastState,
    obj: u32,
    sid: u32,
    r0: &trusted.CellReader,
    rec: &trusted.ShapeRecord,
): FastOutcome {
    if rec.prototype == realm.ProtoNull {
        if IsRawJsonShape(rec) {
            sz := cell.ObjectCellSize(0, u32(rec.inline_cap))
            or := r0.Resize(sz) else {
                return FastOutcome.Bail
            }
            raw_v := or.Value(cell.InlineSlotOffset(0, 0))
            if Trunc[u32](raw_v >> 32) != word.HiString {
                return FastOutcome.Bail
            }
            out.AppendRawString(rc.Cells(), Trunc[u32](raw_v)) else {
                return FastOutcome.Oom
            }
            return FastOutcome.Ok
        }
    } else {
        if !s.protos.obj_proto_clean || rec.realm_subspace != s.protos.subspace {
            return FastOutcome.Bail
        }
        if rec.prototype != s.protos.obj_proto_intr && rec.prototype != s.protos.obj_proto_obj {
            return FastOutcome.Bail
        }
    }
    // Single pass over descriptors: reject own `toJSON` (even non-enumerable) and any enumerable string accessor.
    cl := rc.Cells()
    to_json := s.protos.to_json_atom
    n := u32(rec.prop_count)
    var all_clean := true
    var i: u32 = 0
    for i < n {
        d := rec.descriptors.At(i)
        key := shape.DescriptorKey(d)
        if key == to_json {
            return FastOutcome.Bail
        }
        attrs := shape.DescriptorAttrs(d)
        if (attrs & (shape.AttrPrivate | shape.AttrEnumerable)) != shape.AttrEnumerable || symbol.IsSymbol(cl, key) {
            all_clean = false
        } else if (attrs & shape.AttrAccessor) != 0 {
            return FastOutcome.Bail
        }
        i = i +% 1
    }
    if all_clean {
        way := s.CacheCleanShape(rc, sid, rec) else {
            return FastOutcome.Oom
        }
        if way >= 0 {
            meta := s.CleanMetaAt(way)
            return FastSerializeCleanObject(rc, out, s, obj, r0, meta)
        }
    }
    return FastSerializeObjectBody(rc, out, s, obj, r0, rec, all_clean)
}

/// Emits own integer elements (ECMA-262 10.1.11.1 step 2) directly from lattice store `el_idx`.
FastSerializeOwnElements(
    rc: &FastReadCtx,
    out: mut JsonBuf,
    s: mut FastState,
    kind: u8,
    el_idx: u32,
    any: mut bool,
): FastOutcome {
    c := rc.c
    bt := rc.bt
    sh := bt.ReadCell(c, el_idx, elements.StoreHeaderBytes) else {
        return FastOutcome.Bail
    }
    sv_len := sh.U32(elements.OffStoreLength)
    if sv_len == 0 {
        return FastOutcome.Ok
    }
    sv_cap := sh.U32(elements.OffStoreCapacity)
    sv_start := sh.U32(elements.OffStoreStart)
    sr := sh.Resize(elements.LatticeStoreBytes(kind, sv_cap)) else {
        return FastOutcome.Bail
    }
    cl := rc.Cells()
    var i: u32 = 0
    for i < sv_len {
        s.members = s.members +% 1
        if s.members >= s.next_poll {
            s.next_poll = s.members +% 4096
            if rc.TermPending() {
                return FastOutcome.Term
            }
        }
        if val := ReadLatticeSlotFast(&sr, kind, sv_cap, sv_start +% i) {
            r := FastEmitMemberVal(rc, out, s, cl, true, i, 0, val, any)
            if r != FastOutcome.Ok {
                return r
            }
        }
        i = i +% 1
    }
    return FastOutcome.Ok
}

/// Serializes a cached `JsonCleanShapeMeta` object with zero `GetShape`, zero descriptor lookups, and pre-quoted keys.
FastSerializeCleanObject(
    rc: &FastReadCtx,
    out: mut JsonBuf,
    s: mut FastState,
    obj: u32,
    r0: &trusted.CellReader,
    meta: runtime.JsonCleanShapeMeta,
): FastOutcome {
    if s.depth >= MaxNesting || ((s.depth & 7) == 7 && !rc.HasStackRoom(NestReserveBytes)) {
        return FastOutcome.RangeError
    }
    if s.OnCycle(obj) {
        return FastOutcome.Circular
    }
    or := r0.Resize(u64(meta.obj_size)) else {
        return FastOutcome.Bail
    }
    kind := or.U8(cage.OffAux8) & cage.KindMask
    el_idx := or.U32(cage.OffElements)
    if el_idx != 0 && !elements.IsLatticeKind(kind) {
        return FastOutcome.Bail
    }
    if !s.has_gap && el_idx == 0 && meta.prop_count <= meta.inline_cap {
        return FastSerializeCleanCompactInline(rc, out, s, obj, &or, meta)
    }
    s.PushCycle(obj) else {
        return FastOutcome.Oom
    }
    s.depth += 1
    out_r := FastSerializeCleanGeneral(rc, out, s, &or, kind, el_idx, meta)
    s.PopCycle()
    s.depth -= 1
    return out_r
}

/// Ultra-hot loop for compact JSON (`!has_gap`), element-free, all-inline cached plain objects:
/// single object-level `out.Ensure(total_key_bytes + n * 16 + 2)` + `slots_identity` direct slot indexing.
/// Leaf objects avoid `PushCycle`/`PopCycle` until a nested `HiObject` value is encountered.
FastSerializeCleanCompactInline(
    rc: &FastReadCtx,
    out: mut JsonBuf,
    s: mut FastState,
    obj: u32,
    or: &trusted.CellReader,
    meta: runtime.JsonCleanShapeMeta,
): FastOutcome {
    n := Cast[int](meta.prop_count)
    s.members = s.members +% u64(meta.prop_count) +% 1
    if s.members >= s.next_poll {
        s.next_poll = s.members +% 4096
        if rc.TermPending() {
            return FastOutcome.Term
        }
    }
    // One-shot object-level Ensure covering `{`, all pre-quoted keys, up to 16 bytes per field value, and `}`.
    need := Cast[int](meta.total_key_bytes) + n * 16 + 2
    out.Ensure(need) else {
        return FastOutcome.Oom
    }
    out.buf[out.len] = 0x7B
    out.len += 1
    return FastSerializeCleanCompactBody(rc, out, s, obj, or, meta)
}

/// Shared body for `FastSerializeCleanCompactInline` and uniform `KindPackedRef32` array serialization:
/// caller has already ensured `total_key_bytes + prop_count * 16 + 2` output headroom and written `{`.
FastSerializeCleanCompactBody(
    rc: &FastReadCtx,
    out: mut JsonBuf,
    s: mut FastState,
    obj: u32,
    or: &trusted.CellReader,
    meta: runtime.JsonCleanShapeMeta,
): FastOutcome {
    c := rc.c
    bt := rc.bt
    n := Cast[int](meta.prop_count)
    var pushed := false
    defer {
        if pushed {
            s.PopCycle()
            s.depth -= 1
        }
    }
    if n > 0 {
        ob := Cast[int](meta.offs_base)
        sb := Cast[int](meta.slots_base)
        base_off := u64(meta.base_off)
        id_slots := meta.slots_identity
        var offs := if s.use_persist { s.pcache.clean_offs.Items() } else { s.local_offs.Items() }
        var slots := if s.use_persist { s.pcache.clean_slots.Items() } else { s.local_slots.Items() }
        var kbytes := if s.use_persist { s.pcache.clean_bytes.Items() } else { s.local_bytes.Items() }
        keys_end := Cast[int](offs[ob + n])
        var any := false
        for i in 0..n {
            if n > 1024 && (i & 4095) == 4095 && rc.TermPending() {
                return FastOutcome.Term
            }
            slot := if id_slots { Cast[u64](i) } else { u64(slots[sb + i]) }
            val := or.Value(base_off +% (slot << 3))
            hi := Trunc[u32](val >> 32)
            if val == word.Undefined || hi == word.HiSymbol {
                continue
            }
            if hi == word.HiBigInt {
                return FastOutcome.Bail
            }
            k0 := Cast[int](offs[ob + i])
            k1 := Cast[int](offs[ob + i + 1])
            ks := if any { k0 } else { k0 + 1 }
            klen := k1 - ks
            (mut out.buf[out.len..out.len + klen]).CopyFrom(kbytes[ks..k1])
            out.len += klen
            if !meta.key_ascii {
                out.ascii = false
            }
            if hi == word.HiInt32 {
                out.AppendInt32Unchecked(Trunc[i32](Trunc[u32](val)))
            } else if hi == word.HiString {
                before_v := out.len
                QuoteStringFastWithRoom(out, c, bt, Trunc[u32](val), 16) else {
                    return FastOutcome.Oom
                }
                if out.len - before_v > 16 {
                    rem := (keys_end - k1) + (n - 1 - i) * 16 + 1
                    if rem > out.buf.Len() - out.len {
                        out.Ensure(rem) else {
                            return FastOutcome.Oom
                        }
                    }
                }
            } else if val == word.True {
                out.AppendTrueUnchecked()
            } else if val == word.False {
                out.AppendFalseUnchecked()
            } else if val == word.Null {
                out.AppendNullUnchecked()
            } else if val < word.DoubleLimit {
                before_v := out.len
                out.AppendDouble(f64.FromBits(val)) else {
                    return FastOutcome.Oom
                }
                if out.len - before_v > 16 {
                    rem := (keys_end - k1) + (n - 1 - i) * 16 + 1
                    if rem > out.buf.Len() - out.len {
                        out.Ensure(rem) else {
                            return FastOutcome.Oom
                        }
                    }
                }
            } else if hi == word.HiObject {
                if !pushed {
                    s.PushCycle(obj) else {
                        return FastOutcome.Oom
                    }
                    s.depth += 1
                    pushed = true
                }
                r := FastSerializeObjOrArr(rc, out, s, Trunc[u32](val))
                if r != FastOutcome.Ok {
                    return r
                }
                offs = if s.use_persist { s.pcache.clean_offs.Items() } else { s.local_offs.Items() }
                slots = if s.use_persist { s.pcache.clean_slots.Items() } else { s.local_slots.Items() }
                kbytes = if s.use_persist { s.pcache.clean_bytes.Items() } else { s.local_bytes.Items() }
                rem := (keys_end - k1) + (n - 1 - i) * 16 + 1
                if rem > out.buf.Len() - out.len {
                    out.Ensure(rem) else {
                        return FastOutcome.Oom
                    }
                }
            } else {
                return FastOutcome.Bail
            }
            any = true
        }
    }
    out.buf[out.len] = 0x7D
    out.len += 1
    return FastOutcome.Ok
}

/// Cached clean-shape serializer handling own elements, overflow slots, and pretty-printed `has_gap`.
FastSerializeCleanGeneral(
    rc: &FastReadCtx,
    out: mut JsonBuf,
    s: mut FastState,
    or: &trusted.CellReader,
    kind: u8,
    el_idx: u32,
    meta: runtime.JsonCleanShapeMeta,
): FastOutcome {
    c := rc.c
    bt := rc.bt
    out.PushByte(0x7B) else {
        return FastOutcome.Oom
    }
    var any := false
    if el_idx != 0 {
        er := FastSerializeOwnElements(rc, out, s, kind, el_idx, mut any)
        if er != FastOutcome.Ok {
            return er
        }
    }
    n := Cast[int](meta.prop_count)
    if n > 0 {
        inline_cap := meta.inline_cap
        var ov_r := trusted.NoCellReader
        var has_ov := false
        if meta.prop_count > inline_cap {
            ov_idx := or.U32(cage.OffOverflow)
            if ov_idx != 0 {
                ov_h := bt.ReadCell(c, ov_idx, cell.OverflowHeaderBytes) else {
                    return FastOutcome.Bail
                }
                ov_cap := ov_h.U32(cell.OffOverflowCap)
                ov_r = ov_h.Resize(cell.OverflowCellSize(ov_cap)) else {
                    return FastOutcome.Bail
                }
                has_ov = true
            }
        }
        ob := Cast[int](meta.offs_base)
        sb := Cast[int](meta.slots_base)
        base_off := u64(meta.base_off)
        id_slots := meta.slots_identity
        for i in 0..n {
            s.members = s.members +% 1
            if s.members >= s.next_poll {
                s.next_poll = s.members +% 4096
                if rc.TermPending() {
                    return FastOutcome.Term
                }
            }
            slot := if id_slots { Trunc[u16](Cast[u64](i)) } else { s.CleanSlotAt(sb + i) }
            val := if slot < inline_cap {
                or.Value(base_off +% (u64(slot) << 3))
            } else if has_ov {
                ov_r.Value(cell.OverflowSlotOffset(u32(slot -% inline_cap)))
            } else {
                word.Undefined
            }
            hi := Trunc[u32](val >> 32)
            if val == word.Undefined || hi == word.HiSymbol {
                continue
            }
            if hi == word.HiBigInt {
                return FastOutcome.Bail
            }
            k0 := Cast[int](s.CleanOffAt(ob + i))
            k1 := Cast[int](s.CleanOffAt(ob + i + 1))
            if s.has_gap {
                FastSep(out, &*s, !any) else {
                    return FastOutcome.Oom
                }
                klen := k1 - k0
                if klen > out.buf.Len() - out.len {
                    out.Grow(klen + 16) else {
                        return FastOutcome.Oom
                    }
                }
                (mut out.buf[out.len..out.len + klen]).CopyFrom(s.CleanBytesSlice(k0, k1))
                out.len += klen
            } else {
                ks := if any { k0 } else { k0 + 1 }
                klen := k1 - ks
                if klen > out.buf.Len() - out.len {
                    out.Grow(klen + 16) else {
                        return FastOutcome.Oom
                    }
                }
                (mut out.buf[out.len..out.len + klen]).CopyFrom(s.CleanBytesSlice(ks, k1))
                out.len += klen
            }
            if !meta.key_ascii {
                out.ascii = false
            }
            r := FastEmitValue(rc, out, s, val)
            if r != FastOutcome.Ok {
                return r
            }
            any = true
        }
    }
    FastClose(out, &*s, any, 0x7D) else {
        return FastOutcome.Oom
    }
    return FastOutcome.Ok
}

/// Emits one uncached object member (index or named key + value) directly on the fast path.
FastEmitMemberVal(
    rc: &FastReadCtx,
    out: mut JsonBuf,
    s: mut FastState,
    cl: string.Cells,
    is_index: bool,
    idx_key: u32,
    atom_key: u32,
    val: word.Value,
    any: mut bool,
): FastOutcome {
    hi := Trunc[u32](val >> 32)
    if val == word.Undefined || hi == word.HiSymbol {
        return FastOutcome.Ok
    }
    if hi == word.HiBigInt {
        return FastOutcome.Bail
    }
    FastSep(out, &*s, !*any) else {
        return FastOutcome.Oom
    }
    if is_index {
        QuoteIndexKeyColon(out, idx_key, s.has_gap) else {
            return FastOutcome.Oom
        }
    } else {
        QuoteKeyColon(out, cl, atom_key, s.has_gap) else {
            return FastOutcome.Oom
        }
    }
    r := FastEmitValue(rc, out, s, val)
    if r == FastOutcome.Ok {
        *any = true
    }
    return r
}

/// Serializes an uncached plain ordinary object directly from its elements store (if any) and shape descriptors.
FastSerializeObjectBody(
    rc: &FastReadCtx,
    out: mut JsonBuf,
    s: mut FastState,
    obj: u32,
    r0: &trusted.CellReader,
    rec: &trusted.ShapeRecord,
    all_clean: bool,
): FastOutcome {
    if s.depth >= MaxNesting || ((s.depth & 7) == 7 && !rc.HasStackRoom(NestReserveBytes)) {
        return FastOutcome.RangeError
    }
    if s.OnCycle(obj) {
        return FastOutcome.Circular
    }
    int_words := u32(rec.internal_words)
    inline_cap := u32(rec.inline_cap)
    obj_size := cell.ObjectCellSize(int_words, inline_cap)
    or := r0.Resize(obj_size) else {
        return FastOutcome.Bail
    }
    kind := or.U8(cage.OffAux8) & cage.KindMask
    el_idx := or.U32(cage.OffElements)
    if el_idx != 0 && !elements.IsLatticeKind(kind) {
        return FastOutcome.Bail
    }
    s.PushCycle(obj) else {
        return FastOutcome.Oom
    }
    s.depth += 1
    out_r := FastSerializeObjectInner(rc, out, s, &or, rec, kind, el_idx, int_words, inline_cap, all_clean)
    s.PopCycle()
    s.depth -= 1
    return out_r
}

/// Body of uncached `FastSerializeObjectBody` while `obj` is pushed on `s.cycle`.
FastSerializeObjectInner(
    rc: &FastReadCtx,
    out: mut JsonBuf,
    s: mut FastState,
    or: &trusted.CellReader,
    rec: &trusted.ShapeRecord,
    kind: u8,
    el_idx: u32,
    int_words: u32,
    inline_cap: u32,
    all_clean: bool,
): FastOutcome {
    out.PushByte(0x7B) else {
        return FastOutcome.Oom
    }
    cl := rc.Cells()
    var any := false
    if el_idx != 0 {
        er := FastSerializeOwnElements(rc, out, s, kind, el_idx, mut any)
        if er != FastOutcome.Ok {
            return er
        }
    }
    n := u32(rec.prop_count)
    if n > 0 {
        c := rc.c
        bt := rc.bt
        var ov_r := trusted.NoCellReader
        var has_ov := false
        if n > inline_cap {
            ov_idx := or.U32(cage.OffOverflow)
            if ov_idx != 0 {
                ov_h := bt.ReadCell(c, ov_idx, cell.OverflowHeaderBytes) else {
                    return FastOutcome.Bail
                }
                ov_cap := ov_h.U32(cell.OffOverflowCap)
                ov_r = ov_h.Resize(cell.OverflowCellSize(ov_cap)) else {
                    return FastOutcome.Bail
                }
                has_ov = true
            }
        }
        base_off := cell.InlineSlotOffset(int_words, 0)
        var i: u32 = 0
        for i < n {
            s.members = s.members +% 1
            if s.members >= s.next_poll {
                s.next_poll = s.members +% 4096
                if rc.TermPending() {
                    return FastOutcome.Term
                }
            }
            d := rec.descriptors.At(i)
            key := shape.DescriptorKey(d)
            if !all_clean {
                attrs := shape.DescriptorAttrs(d)
                if (attrs & (shape.AttrPrivate | shape.AttrEnumerable)) != shape.AttrEnumerable || symbol.IsSymbol(cl, key) {
                    i = i +% 1
                    continue
                }
            }
            slot := shape.DescriptorSlot(d)
            val := if slot < inline_cap {
                or.Value(base_off +% (u64(slot) << 3))
            } else if has_ov {
                ov_r.Value(cell.OverflowSlotOffset(slot -% inline_cap))
            } else {
                word.Undefined
            }
            r := FastEmitMemberVal(rc, out, s, cl, false, 0, key, val, mut any)
            if r != FastOutcome.Ok {
                return r
            }
            i = i +% 1
        }
    }
    FastClose(out, &*s, any, 0x7D) else {
        return FastOutcome.Oom
    }
    return FastOutcome.Ok
}

const UniformRef32MinLen: u32 = 4

/// Serializes a plain Array exotic object directly from its lattice elements store, skipping `IndexString` interning.
FastSerializeArray(
    rc: &FastReadCtx,
    out: mut JsonBuf,
    s: mut FastState,
    obj: u32,
    sid: u32,
    r0: &trusted.CellReader,
    rec: &trusted.ShapeRecord,
): FastOutcome {
    if !s.protos.arr_proto_clean || rec.realm_subspace != s.protos.subspace {
        return FastOutcome.Bail
    }
    if rec.prototype != s.protos.arr_proto_intr && rec.prototype != s.protos.arr_proto_obj {
        return FastOutcome.Bail
    }
    if rec.prop_count > 0 && rc.ss.LookupPropertyIn(sid, rec, s.protos.to_json_atom, s.protos.to_json_hash).IsSome() {
        return FastOutcome.Bail
    }
    if s.depth >= MaxNesting || ((s.depth & 7) == 7 && !rc.HasStackRoom(NestReserveBytes)) {
        return FastOutcome.RangeError
    }
    if s.OnCycle(obj) {
        return FastOutcome.Circular
    }
    ar := r0.Resize(24) else {
        return FastOutcome.Bail
    }
    kind := ar.U8(cage.OffAux8) & cage.KindMask
    if !elements.IsLatticeKind(kind) {
        return FastOutcome.Bail
    }
    el_idx := ar.U32(cage.OffElements)
    arr_len := ReadArrayLenWord(ar.Value(elements.OffArrayLength))
    need_cycle := kind != elements.KindPackedInt32 && kind != elements.KindPackedDouble && kind != elements.KindPackedAny
    if need_cycle {
        s.PushCycle(obj) else {
            return FastOutcome.Oom
        }
    }
    s.depth += 1
    out_r := FastSerializeArrayInner(rc, out, s, obj, kind, el_idx, arr_len, need_cycle)
    s.depth -= 1
    if need_cycle {
        s.PopCycle()
    }
    return out_r
}

/// Body of `FastSerializeArray` with tight loops for packed Ref32/Int32/Any stores and lazy cycle tracking for
/// non-Ref32 arrays.
FastSerializeArrayInner(
    rc: &FastReadCtx,
    out: mut JsonBuf,
    s: mut FastState,
    obj: u32,
    kind: u8,
    el_idx: u32,
    arr_len: u32,
    cycle_pushed: bool,
): FastOutcome {
    out.PushByte(0x5B) else {
        return FastOutcome.Oom
    }
    var pushed := false
    defer {
        if pushed {
            s.PopCycle()
        }
    }
    if arr_len > 0 {
        var sv_len: u32 = 0
        var sv_cap: u32 = 0
        var sv_start: u32 = 0
        var sr := trusted.NoCellReader
        if el_idx != 0 {
            c := rc.c
            bt := rc.bt
            sh := bt.ReadCell(c, el_idx, elements.StoreHeaderBytes) else {
                return FastOutcome.Bail
            }
            sv_len = sh.U32(elements.OffStoreLength)
            sv_cap = sh.U32(elements.OffStoreCapacity)
            sv_start = sh.U32(elements.OffStoreStart)
            if sv_len > 0 {
                sr = sh.Resize(elements.LatticeStoreBytes(kind, sv_cap)) else {
                    return FastOutcome.Bail
                }
            }
        }
        // Specialized compact loops for the two most common homogeneous packed arrays: Ref32 (array of objects) and Int32.
        if !s.has_gap && sv_len >= arr_len {
            if kind == elements.KindPackedRef32 {
                c := rc.c
                bt := rc.bt
                var off := elements.StoreHeaderBytes +% 4 *% u64(sv_start)
                var k: u32 = 0
                var u_sid: u32 = 0
                var u_meta: ?runtime.JsonCleanShapeMeta = none
                var u_need: int = 0
                var u_step_members: u64 = 0
                can_uniform := arr_len >= UniformRef32MinLen && s.depth < MaxNesting - 1 && rc.HasStackRoom(NestReserveBytes)
                for k < arr_len {
                    raw := sr.U32(off)
                    if um := u_meta {
                        if raw != 0 && !s.OnCycle(raw) {
                            if ir := bt.ReadCell(c, raw, u64(um.obj_size)) {
                                if ir.U32(cage.OffShapeId) == u_sid &&
                                    ir.U32(cage.OffElements) == 0 &&
                                    (ir.U8(cage.OffAux8) & cage.KindMask) != elements.KindDictionary {
                                    s.members = s.members +% u_step_members
                                    if s.members >= s.next_poll {
                                        s.next_poll = s.members +% 4096
                                        if rc.TermPending() {
                                            return FastOutcome.Term
                                        }
                                    }
                                    out.Ensure(u_need) else {
                                        return FastOutcome.Oom
                                    }
                                    if k != 0 {
                                        out.buf[out.len] = 0x2C
                                        out.len += 1
                                    }
                                    out.buf[out.len] = 0x7B
                                    out.len += 1
                                    r := FastSerializeCleanCompactBody(rc, out, s, raw, &ir, um)
                                    if r != FastOutcome.Ok {
                                        return r
                                    }
                                    off = off +% 4
                                    k = k +% 1
                                    continue
                                }
                            }
                        }
                    }
                    s.members = s.members +% 1
                    if s.members >= s.next_poll {
                        s.next_poll = s.members +% 4096
                        if rc.TermPending() {
                            return FastOutcome.Term
                        }
                    }
                    if k != 0 {
                        out.PushByte(0x2C) else {
                            return FastOutcome.Oom
                        }
                    }
                    if raw == 0 {
                        out.AppendNull() else {
                            return FastOutcome.Oom
                        }
                    } else {
                        r := FastSerializeObjOrArr(rc, out, s, raw)
                        if r != FastOutcome.Ok {
                            return r
                        }
                        if can_uniform && u_sid == 0 {
                            item_sid := bt.CellLoadShapeId(c, raw, cage.ObjectHeaderBytes)
                            if item_meta := s.LookupCleanMeta(item_sid) {
                                if item_meta.prop_count <= item_meta.inline_cap {
                                    u_sid = item_sid
                                    u_meta = some(item_meta)
                                    u_need = Cast[int](item_meta.total_key_bytes) + Cast[int](item_meta.prop_count) * 16 + 3
                                    u_step_members = u64(item_meta.prop_count) +% 2
                                }
                            }
                        }
                    }
                    off = off +% 4
                    k = k +% 1
                }
                out.PushByte(0x5D) else {
                    return FastOutcome.Oom
                }
                return FastOutcome.Ok
            }
            if kind == elements.KindPackedInt32 {
                var off := elements.StoreHeaderBytes +% 4 *% u64(sv_start)
                var k: u32 = 0
                for k < arr_len {
                    var chunk := arr_len -% k
                    if chunk > 256 {
                        chunk = 256
                    }
                    out.Ensure(Cast[int](chunk) * 12 + 1) else {
                        return FastOutcome.Oom
                    }
                    var j: u32 = 0
                    for j < chunk {
                        if k != 0 {
                            out.buf[out.len] = 0x2C
                            out.len += 1
                        }
                        out.AppendInt32Unchecked(Trunc[i32](sr.U32(off)))
                        off = off +% 4
                        k = k +% 1
                        j = j +% 1
                    }
                    s.members = s.members +% u64(chunk)
                    if s.members >= s.next_poll {
                        s.next_poll = s.members +% 4096
                        if rc.TermPending() {
                            return FastOutcome.Term
                        }
                    }
                }
                out.buf[out.len] = 0x5D
                out.len += 1
                return FastOutcome.Ok
            }
            if kind == elements.KindPackedAny {
                var off := elements.StoreHeaderBytes +% 8 *% u64(sv_start)
                var k: u32 = 0
                for k < arr_len {
                    s.members = s.members +% 1
                    if s.members >= s.next_poll {
                        s.next_poll = s.members +% 4096
                        if rc.TermPending() {
                            return FastOutcome.Term
                        }
                    }
                    if k != 0 {
                        out.PushByte(0x2C) else {
                            return FastOutcome.Oom
                        }
                    }
                    elem := sr.Value(off)
                    if elem == word.Hole || elem == word.Undefined {
                        out.AppendNull() else {
                            return FastOutcome.Oom
                        }
                    } else {
                        hi := Trunc[u32](elem >> 32)
                        if hi == word.HiString {
                            QuoteStringFast(out, rc.c, rc.bt, Trunc[u32](elem)) else {
                                return FastOutcome.Oom
                            }
                        } else if hi == word.HiInt32 {
                            out.AppendInt32(Trunc[i32](Trunc[u32](elem))) else {
                                return FastOutcome.Oom
                            }
                        } else if elem == word.True {
                            out.AppendTrue() else {
                                return FastOutcome.Oom
                            }
                        } else if elem == word.False {
                            out.AppendFalse() else {
                                return FastOutcome.Oom
                            }
                        } else if elem == word.Null || hi == word.HiSymbol {
                            out.AppendNull() else {
                                return FastOutcome.Oom
                            }
                        } else if elem < word.DoubleLimit {
                            out.AppendDouble(f64.FromBits(elem)) else {
                                return FastOutcome.Oom
                            }
                        } else if hi == word.HiObject {
                            if !cycle_pushed && !pushed {
                                s.PushCycle(obj) else {
                                    return FastOutcome.Oom
                                }
                                pushed = true
                            }
                            r := FastSerializeObjOrArr(rc, out, s, Trunc[u32](elem))
                            if r != FastOutcome.Ok {
                                return r
                            }
                        } else {
                            return FastOutcome.Bail
                        }
                    }
                    off = off +% 8
                    k = k +% 1
                }
                out.PushByte(0x5D) else {
                    return FastOutcome.Oom
                }
                return FastOutcome.Ok
            }
        }
        var k: u32 = 0
        for k < arr_len {
            s.members = s.members +% 1
            if s.members >= s.next_poll {
                s.next_poll = s.members +% 4096
                if rc.TermPending() {
                    return FastOutcome.Term
                }
            }
            FastSep(out, &*s, k == 0) else {
                return FastOutcome.Oom
            }
            if k >= sv_len {
                out.AppendNull() else {
                    return FastOutcome.Oom
                }
                k = k +% 1
                continue
            }
            elem := ReadLatticeSlotFast(&sr, kind, sv_cap, sv_start +% k) else {
                out.AppendNull() else {
                    return FastOutcome.Oom
                }
                k = k +% 1
                continue
            }
            hi := Trunc[u32](elem >> 32)
            if elem == word.Undefined || hi == word.HiSymbol {
                out.AppendNull() else {
                    return FastOutcome.Oom
                }
                k = k +% 1
                continue
            }
            if hi == word.HiBigInt {
                return FastOutcome.Bail
            }
            if hi == word.HiObject && !cycle_pushed && !pushed {
                s.PushCycle(obj) else {
                    return FastOutcome.Oom
                }
                pushed = true
            }
            r := FastEmitValue(rc, out, s, elem)
            if r != FastOutcome.Ok {
                return r
            }
            k = k +% 1
        }
    }
    FastClose(out, &*s, arr_len > 0, 0x5D) else {
        return FastOutcome.Oom
    }
    return FastOutcome.Ok
}
