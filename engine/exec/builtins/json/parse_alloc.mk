import builtins.array
import oct_heap.barrier
import oct_heap.cage
import oct_heap.halo
import oct_heap.trusted
import oct_heap.word
import oct_object.elements
import oct_object.exotic
import oct_object.realm
import runtime
import std.build

// One-shot object and exact-capacity array materializers for `JSON.parse` (`parse.mk`):
// - Plain objects (<= 64 properties) allocate their inline-sized cell (`4/8/16/32/64`) in ONE `h.Alloc` + ONE
// `CellWriteBytes` for nursery/primitive cells (exact BR4 `InitValue` fallback on old-space spill with refs).
// - Small arrays (<= 64 elements) and large arrays (> 64 elements, collected in 64-element nursery chunks) allocate their
// final lattice store ONCE with exact `cap == count` and narrowest E5 kind, keeping arrays like `keys.json`'s
// 2,000-object array (8,024 bytes) in the nursery with zero large-space promotion and writing
// nursery/primitive stores via bulk `CellWriteBytes`.

/// Writes little-endian 32-bit word `w` into `dst[off..off+4]`.
WriteLeU32(dst: mut []u8, off: int, w: u32) {
    dst[off] = Trunc[u8](w)
    dst[off + 1] = Trunc[u8](w >> 8)
    dst[off + 2] = Trunc[u8](w >> 16)
    dst[off + 3] = Trunc[u8](w >> 24)
}

/// Writes little-endian 64-bit value word `w` into `dst[off..off+8]`.
WriteLeU64(dst: mut []u8, off: int, w: u64) {
    dst[off] = Trunc[u8](w)
    dst[off + 1] = Trunc[u8](w >> 8)
    dst[off + 2] = Trunc[u8](w >> 16)
    dst[off + 3] = Trunc[u8](w >> 24)
    dst[off + 4] = Trunc[u8](w >> 32)
    dst[off + 5] = Trunc[u8](w >> 40)
    dst[off + 6] = Trunc[u8](w >> 48)
    dst[off + 7] = Trunc[u8](w >> 56)
}

/// Converts an Int32 or boxed Double value word to raw IEEE-754 double bits for `KindPackedDouble` stores.
ElemDoubleBits(v: word.Value): u64 {
    if Trunc[u32](v >> 32) == word.HiInt32 {
        return f64(Trunc[i32](Trunc[u32](v))).Bits()
    }
    return v
}

/// Packs one value word `v` into `pack` at element index `j` for packed lattice kind `kind`.
PackLatticeElem(pack: mut []u8, kind: u8, j: int, v: word.Value) {
    if kind == elements.KindPackedRef32 || kind == elements.KindPackedInt32 {
        WriteLeU32(pack, j * 4, Trunc[u32](v))
    } else if kind == elements.KindPackedDouble {
        WriteLeU64(pack, j * 8, ElemDoubleBits(v))
    } else {
        WriteLeU64(pack, j * 8, v)
    }
}

/// Non-recursive leaf helper: allocates an inline-sized ordinary JSON object of <= 16 properties (`internal_words == 0`)
/// using direct open-nursery-block `Cage.InitWord1` + `Cage.InitValueSlot` writes (zero stack pack zeroing, zero
/// `WriteLeU64`, zero double copy, zero `BlockTable.GetDesc`), with exact `CellWriteBytes` / BR4 `InitValue` fallbacks.
AllocFastObj16(env: mut runtime.Env, vt: &runtime.Temps, vbuf: []word.Value, vbase: u64, count: u32, ref_mask: u64, sid: u32): word.Value {
    inline_cap := u32(ObjInlineBucket(count).cap)
    size := 16 +% u64(inline_cap) *% 8
    if build.Profile != build.ProfileKind.Release {
        rec := env.ss.GetShape(sid)
        // INVARIANT O1: fast JSON objects use ordinary shapes with 0 internal words and exact bucket inline_cap.
        Assert(rec.internal_words == 0 && u32(rec.inline_cap) == inline_cap && u32(rec.prop_count) == count)
    }
    if inline_cap == 4 {
        var body := [u64(0), word.Undefined, word.Undefined, word.Undefined, word.Undefined]
        for j in 0..count {
            slot := vbase +% u64(j)
            body[1 + Cast[int](j)] = if (ref_mask & (u64(1) << j)) != 0 {
                vt.Load(&*env.vs, slot)
            } else {
                vbuf[Cast[int](slot)]
            }
        }
        if fresh := runtime.TryFreshObject(env.s.c, &*env.s.bt, mut *env.s.nursery, mut *env.s.agent_cx, sid, &body) {
            return fresh
        }
    }
    var h := runtime.HeapOf(mut *env.s)
    idx := h.Alloc(size, sid, elements.KindPackedInt32) else {
        return runtime.InternalIn(env)
    }
    vb := Cast[int](vbase)
    open := env.s.nursery.OpenBlock()
    if open != 0 && (idx >> 12) == open {
        bounds := env.s.nursery.OpenBounds(&*env.s.agent_cx)
        c := env.s.c
        if !c.InitWord1(bounds, idx, size, 0, 0) {
            return runtime.InternalIn(env)
        }
        var i: u32 = 0
        for i < count {
            w := if (ref_mask & (u64(1) << i)) != 0 {
                vt.Load(&*env.vs, vbase +% u64(i))
            } else {
                vbuf[vb + Cast[int](i)]
            }
            if !c.InitValueSlot(bounds, idx, size, 16 +% (u64(i) << 3), w) {
                return runtime.InternalIn(env)
            }
            i = i +% 1
        }
        for i < inline_cap {
            if !c.InitValueSlot(bounds, idx, size, 16 +% (u64(i) << 3), word.Undefined) {
                return runtime.InternalIn(env)
            }
            i = i +% 1
        }
        return (u64(word.TagObject) << 48) | u64(idx)
    }
    if ref_mask == 0 || halo.IndexInNursery(&*env.s.bt, idx) {
        var pack: [136]u8 = [0; 136]
        var i: u32 = 0
        for i < count {
            w := if (ref_mask & (u64(1) << i)) != 0 {
                vt.Load(&*env.vs, vbase +% u64(i))
            } else {
                vbuf[vb + Cast[int](i)]
            }
            WriteLeU64(mut pack, 8 + Cast[int](i) * 8, w)
            i = i +% 1
        }
        for i < inline_cap {
            WriteLeU64(mut pack, 8 + Cast[int](i) * 8, word.Undefined)
            i = i +% 1
        }
        body_len := 8 + Cast[int](inline_cap) * 8
        if !env.s.bt.CellWriteBytes(env.s.c, idx, size, 8, pack[0..body_len]) {
            return runtime.InternalIn(env)
        }
        return (u64(word.TagObject) << 48) | u64(idx)
    }
    var h2 := runtime.HeapOf(mut *env.s)
    if !h2.Blocks().CellInitWord1(h2.Cage(), idx, size, 0, 0) {
        return runtime.InternalIn(env)
    }
    var off: u64 = 16
    var i: u32 = 0
    for i < count {
        w := if (ref_mask & (u64(1) << i)) != 0 {
            vt.Load(&*env.vs, vbase +% u64(i))
        } else {
            vbuf[vb + Cast[int](i)]
        }
        if !h2.InitValue(idx, size, off, w) {
            return runtime.InternalIn(env)
        }
        off = off +% 8
        i = i +% 1
    }
    for i < inline_cap {
        if !h2.InitValue(idx, size, off, word.Undefined) {
            return runtime.InternalIn(env)
        }
        off = off +% 8
        i = i +% 1
    }
    return (u64(word.TagObject) << 48) | u64(idx)
}

/// Non-recursive leaf helper: allocates an inline-sized ordinary JSON object of 17..64 properties (`internal_words == 0`)
/// using direct open-nursery-block `Cage.InitWord1` + `Cage.InitValueSlot` writes, with exact `CellWriteBytes` / BR4 fallbacks.
AllocFastObj64(env: mut runtime.Env, vt: &runtime.Temps, vbuf: []word.Value, vbase: u64, count: u32, ref_mask: u64, sid: u32): word.Value {
    inline_cap := u32(ObjInlineBucket(count).cap)
    size := 16 +% u64(inline_cap) *% 8
    if build.Profile != build.ProfileKind.Release {
        rec := env.ss.GetShape(sid)
        // INVARIANT O1: fast JSON objects use ordinary shapes with 0 internal words and exact bucket inline_cap.
        Assert(rec.internal_words == 0 && u32(rec.inline_cap) == inline_cap && u32(rec.prop_count) == count)
    }
    var h := runtime.HeapOf(mut *env.s)
    idx := h.Alloc(size, sid, elements.KindPackedInt32) else {
        return runtime.InternalIn(env)
    }
    vb := Cast[int](vbase)
    open := env.s.nursery.OpenBlock()
    if open != 0 && (idx >> 12) == open {
        bounds := env.s.nursery.OpenBounds(&*env.s.agent_cx)
        c := env.s.c
        if !c.InitWord1(bounds, idx, size, 0, 0) {
            return runtime.InternalIn(env)
        }
        var i: u32 = 0
        for i < count {
            w := if (ref_mask & (u64(1) << i)) != 0 {
                vt.Load(&*env.vs, vbase +% u64(i))
            } else {
                vbuf[vb + Cast[int](i)]
            }
            if !c.InitValueSlot(bounds, idx, size, 16 +% (u64(i) << 3), w) {
                return runtime.InternalIn(env)
            }
            i = i +% 1
        }
        for i < inline_cap {
            if !c.InitValueSlot(bounds, idx, size, 16 +% (u64(i) << 3), word.Undefined) {
                return runtime.InternalIn(env)
            }
            i = i +% 1
        }
        return (u64(word.TagObject) << 48) | u64(idx)
    }
    if ref_mask == 0 || halo.IndexInNursery(&*env.s.bt, idx) {
        var pack: [520]u8 = [0; 520]
        var i: u32 = 0
        for i < count {
            w := if (ref_mask & (u64(1) << i)) != 0 {
                vt.Load(&*env.vs, vbase +% u64(i))
            } else {
                vbuf[vb + Cast[int](i)]
            }
            WriteLeU64(mut pack, 8 + Cast[int](i) * 8, w)
            i = i +% 1
        }
        for i < inline_cap {
            WriteLeU64(mut pack, 8 + Cast[int](i) * 8, word.Undefined)
            i = i +% 1
        }
        body_len := 8 + Cast[int](inline_cap) * 8
        if !env.s.bt.CellWriteBytes(env.s.c, idx, size, 8, pack[0..body_len]) {
            return runtime.InternalIn(env)
        }
        return (u64(word.TagObject) << 48) | u64(idx)
    }
    var h2 := runtime.HeapOf(mut *env.s)
    if !h2.Blocks().CellInitWord1(h2.Cage(), idx, size, 0, 0) {
        return runtime.InternalIn(env)
    }
    var off: u64 = 16
    var i: u32 = 0
    for i < count {
        w := if (ref_mask & (u64(1) << i)) != 0 {
            vt.Load(&*env.vs, vbase +% u64(i))
        } else {
            vbuf[vb + Cast[int](i)]
        }
        if !h2.InitValue(idx, size, off, w) {
            return runtime.InternalIn(env)
        }
        off = off +% 8
        i = i +% 1
    }
    for i < inline_cap {
        if !h2.InitValue(idx, size, off, word.Undefined) {
            return runtime.InternalIn(env)
        }
        off = off +% 8
        i = i +% 1
    }
    return (u64(word.TagObject) << 48) | u64(idx)
}

/// Materializes `count` buffered properties at `vbase` (`ref_mask`) and `key_buf[kbase..kbase+count]` into one JS object.
Parser.MaterializeObject(mut self, env: mut runtime.Env, vbase: u64, kbase: int, count: u32, ref_mask: u64, seq_hash: u32): word.Value {
    if count == 0 {
        sid := self.ObjRootShape(env, 0, 4) else {
            return word.Exc
        }
        return AllocFastObj16(env, &self.val_temps, self.val_buf[..], vbase, 0, 0, sid)
    }
    if sid := self.ResolveFastShape(env, kbase, count, seq_hash) {
        self.RecordShapeTemplate(env, kbase, count, sid)
        if count <= 16 {
            return AllocFastObj16(env, &self.val_temps, self.val_buf[..], vbase, count, ref_mask, sid)
        }
        return AllocFastObj64(env, &self.val_temps, self.val_buf[..], vbase, count, ref_mask, sid)
    }
    // Fallback (e.g. `DictMaxChildren` reached or `ShapeStress` active): define properties onto an ordinary object.
    t := runtime.Reserve(env, self.fp, 0, 1) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    obj := runtime.OrdinaryCreateFromConstructor(env, word.Undefined, realm.IntrinsicId.ObjectProto)
    if obj >= word.Exc {
        return obj
    }
    t.Store(mut *env.vs, 0, obj)
    vb := Cast[int](vbase)
    var i: u32 = 0
    for i < count {
        atom := self.key_buf[kbase + Cast[int](i)]
        val := if (ref_mask & (u64(1) << i)) != 0 {
            self.val_temps.Load(&*env.vs, vbase +% u64(i))
        } else {
            self.val_buf[vb + Cast[int](i)]
        }
        d := runtime.GenericDefineNamed(env, t.Load(&*env.vs, 0), atom, val)
        if d >= word.Exc {
            return d
        }
        i = i +% 1
    }
    return t.Load(&*env.vs, 0)
}

/// Allocates a packed Array of length `count` (`<= 64`) and store capacity `cap` from `vbase` (`ref_mask`) with exact
/// E5 lattice kind `kind` in ONE array allocation + ONE store allocation (bulk `CellWriteBytes` when nursery/primitive).
Parser.MaterializeArray(
    mut self,
    env: mut runtime.Env,
    vbase: u64,
    count: u32,
    cap: u32,
    kind: u8,
    ref_mask: u64,
    arr_slot: u64,
): word.Value {
    sid := self.ArrayRootShape(env) else {
        return word.Exc
    }
    if count != 0 && count == cap && count <= u32(runtime.SmallArraySlots) {
        var values: [runtime.SmallArraySlots]word.Value = [word.Undefined; runtime.SmallArraySlots]
        for j in 0..count {
            slot := vbase +% u64(j)
            values[Cast[int](j)] = if (ref_mask & (u64(1) << j)) != 0 {
                self.val_temps.Load(&*env.vs, slot)
            } else {
                self.val_buf[Cast[int](slot)]
            }
        }
        if fresh := runtime.TryFreshPackedArray(env.s.c, &*env.s.bt, mut *env.s.nursery, mut *env.s.agent_cx, sid, values[..Cast[int](count)]) {
            return fresh
        }
    }
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    arr := exotic.ArrayCreate(mut h, sid, &rec, 0) else {
        return runtime.InternalIn(env)
    }
    if count == 0 {
        return (u64(word.TagObject) << 48) | u64(arr)
    }
    self.val_temps.Store(mut *env.vs, arr_slot, (u64(word.TagObject) << 48) | u64(arr))
    var h2 := runtime.HeapOf(mut *env.s)
    sv := elements.NewLatticeStore(mut h2, kind, cap, count, 0) else {
        return runtime.InternalIn(env)
    }
    vb := Cast[int](vbase)
    if count <= MaxFastArrElems && (ref_mask == 0 || halo.IndexInNursery(h2.Blocks(), sv.idx)) {
        var pack: [512]u8 = [0; 512]
        var i: u32 = 0
        for i < count {
            v := if (ref_mask & (u64(1) << i)) != 0 {
                self.val_temps.Load(&*env.vs, vbase +% u64(i))
            } else {
                self.val_buf[vb + Cast[int](i)]
            }
            PackLatticeElem(mut pack, kind, Cast[int](i), v)
            i = i +% 1
        }
        stride := if kind == elements.KindPackedRef32 || kind == elements.KindPackedInt32 { 4 } else { 8 }
        if !h2.Blocks().CellWriteBytes(h2.Cage(), sv.idx, sv.size, elements.StoreHeaderBytes, pack[0..Cast[int](count) * stride]) {
            return runtime.InternalIn(env)
        }
    } else {
        var i: u32 = 0
        for i < count {
            v := if (ref_mask & (u64(1) << i)) != 0 {
                self.val_temps.Load(&*env.vs, vbase +% u64(i))
            } else {
                self.val_buf[vb + Cast[int](i)]
            }
            if !elements.WriteSlot(mut h2, &sv, i, v, true) {
                return runtime.InternalIn(env)
            }
            i = i +% 1
        }
    }
    arr_idx := Trunc[u32](self.val_temps.Load(&*env.vs, arr_slot))
    if !elements.InstallStore(mut h2, arr_idx, &sv) || !elements.SetArrayLengthField(mut h2, arr_idx, count) {
        return runtime.InternalIn(env)
    }
    return self.val_temps.Load(&*env.vs, arr_slot)
}

/// Copies all elements from `num_chunks` full 64-element nursery chunk arrays (stored in the `chunks` Array rooted at
/// `val_temps[chunks_slot]`) plus `tail_count` elements at `tail_base` (`tail_ref_mask`) into ONE final packed Array of
/// exact length/capacity `total_len` and narrowest E5 kind `kind`.
Parser.MaterializeChunkedArray(
    mut self,
    env: mut runtime.Env,
    chunks_slot: u64,
    num_chunks: u32,
    tail_base: u64,
    tail_count: u32,
    total_len: u32,
    kind: u8,
    tail_ref_mask: u64,
    final_slot: u64,
): word.Value {
    sid := self.ArrayRootShape(env) else {
        return word.Exc
    }
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    arr := exotic.ArrayCreate(mut h, sid, &rec, 0) else {
        return runtime.InternalIn(env)
    }
    self.val_temps.Store(mut *env.vs, final_slot, (u64(word.TagObject) << 48) | u64(arr))
    var h2 := runtime.HeapOf(mut *env.s)
    sv := elements.NewLatticeStore(mut h2, kind, total_len, total_len, 0) else {
        return runtime.InternalIn(env)
    }
    no_barrier := kind == elements.KindPackedInt32 || kind == elements.KindPackedDouble || halo.IndexInNursery(&*env.s.bt, sv.idx)
    stride := if kind == elements.KindPackedRef32 || kind == elements.KindPackedInt32 { 4 } else { 8 }
    stride64 := Cast[u64](stride)
    stress_slow := (env.s.agent_cx.stress & barrier.StressBarrierSlow) != 0
    var out_i: u32 = 0
    if no_barrier || !stress_slow {
        // Fast chunk copy: 1 `ReadCell` + 1 `CellWriteBytes` per 64-element chunk, 0 per-element HV4 checks.
        // For non-nursery ref stores (`!no_barrier`), performs exact BR4/BR6/BR2(b)/(c) write barriers in bulk:
        // at most 1 `BarrierSlow` per 256-byte card line holding a nursery ref, plus exact slot recording for
        // any ref targeting a `BlockFlagEvacCandidate` block .
        c := env.s.c
        chunks_idx := Trunc[u32](self.val_temps.Load(&*env.vs, chunks_slot))
        ch_oh := env.s.bt.ReadCell(c, chunks_idx, cage.ObjectHeaderBytes) else {
            return runtime.InternalIn(env)
        }
        ch_kind := ch_oh.U8(cage.OffAux8) & cage.KindMask
        ch_el := ch_oh.U32(cage.OffElements)
        ch_sh := env.s.bt.ReadCell(c, ch_el, elements.StoreHeaderBytes) else {
            return runtime.InternalIn(env)
        }
        ch_cap := ch_sh.U32(elements.OffStoreCapacity)
        ch_start := ch_sh.U32(elements.OffStoreStart)
        ch_sr := ch_sh.Resize(elements.LatticeStoreBytes(ch_kind, ch_cap)) else {
            return runtime.InternalIn(env)
        }
        need_barrier := !no_barrier && (env.s.bt.CellLoadGc(c, sv.idx, sv.size) & cage.GcBarrier) != 0
        flag_ref32: u64 = if kind == elements.KindPackedRef32 { barrier.BarrierFlagRef32 } else { 0 }
        var last_dirty_line: u64 = 0xFFFF_FFFF_FFFF_FFFF
        var pack: [512]u8 = [0; 512]
        var ci: u32 = 0
        for ci < num_chunks {
            cw := ReadLatticeSlotFast(&ch_sr, ch_kind, ch_cap, ch_start +% ci) else {
                return runtime.InternalIn(env)
            }
            c_idx := Trunc[u32](cw)
            coh := env.s.bt.ReadCell(c, c_idx, cage.ObjectHeaderBytes) else {
                return runtime.InternalIn(env)
            }
            ckind := coh.U8(cage.OffAux8) & cage.KindMask
            cel := coh.U32(cage.OffElements)
            csh := env.s.bt.ReadCell(c, cel, elements.StoreHeaderBytes) else {
                return runtime.InternalIn(env)
            }
            clen := csh.U32(elements.OffStoreLength)
            ccap := csh.U32(elements.OffStoreCapacity)
            cstart := csh.U32(elements.OffStoreStart)
            csr := csh.Resize(elements.LatticeStoreBytes(ckind, ccap)) else {
                return runtime.InternalIn(env)
            }
            dst_off := elements.StoreHeaderBytes +% u64(out_i) *% stride64
            var j: u32 = 0
            for j < clen {
                elem := ReadLatticeSlotFast(&csr, ckind, ccap, cstart +% j) else {
                    return runtime.InternalIn(env)
                }
                PackLatticeElem(mut pack, kind, Cast[int](j), elem)
                if need_barrier {
                    ref_idx := if kind == elements.KindPackedRef32 {
                        Trunc[u32](elem)
                    } else if word.IsReference(elem) {
                        word.RefIndex(elem)
                    } else {
                        u32(0)
                    }
                    if ref_idx != 0 {
                        sf := env.s.bt.LoadStateFlags(ref_idx >> 12)
                        slot_off := dst_off +% u64(j) *% stride64
                        line := slot_off >> 8
                        if (sf.flags & trusted.BlockFlagEvacCandidate) != 0 {
                            barrier.BarrierSlow(c, mut *env.s.bt, mut *env.s.bctx, mut *env.s.agent_cx, sv.idx, sv.size, ref_idx, slot_off | flag_ref32)
                            if sf.state == trusted.BlockStateNursery {
                                last_dirty_line = line
                            }
                        } else if sf.state == trusted.BlockStateNursery && line != last_dirty_line {
                            barrier.BarrierSlow(c, mut *env.s.bt, mut *env.s.bctx, mut *env.s.agent_cx, sv.idx, sv.size, ref_idx, slot_off | flag_ref32)
                            last_dirty_line = line
                        }
                    }
                }
                j = j +% 1
            }
            if !env.s.bt.CellWriteBytes(c, sv.idx, sv.size, dst_off, pack[0..Cast[int](clen) * stride]) {
                return runtime.InternalIn(env)
            }
            out_i = out_i +% clen
            ci = ci +% 1
        }
        if tail_count > 0 {
            tb := Cast[int](tail_base)
            dst_off := elements.StoreHeaderBytes +% u64(out_i) *% stride64
            var j: u32 = 0
            for j < tail_count {
                elem := if (tail_ref_mask & (u64(1) << j)) != 0 {
                    self.val_temps.Load(&*env.vs, tail_base +% u64(j))
                } else {
                    self.val_buf[tb + Cast[int](j)]
                }
                PackLatticeElem(mut pack, kind, Cast[int](j), elem)
                if need_barrier {
                    ref_idx := if kind == elements.KindPackedRef32 {
                        Trunc[u32](elem)
                    } else if word.IsReference(elem) {
                        word.RefIndex(elem)
                    } else {
                        u32(0)
                    }
                    if ref_idx != 0 {
                        sf := env.s.bt.LoadStateFlags(ref_idx >> 12)
                        slot_off := dst_off +% u64(j) *% stride64
                        line := slot_off >> 8
                        if (sf.flags & trusted.BlockFlagEvacCandidate) != 0 {
                            barrier.BarrierSlow(c, mut *env.s.bt, mut *env.s.bctx, mut *env.s.agent_cx, sv.idx, sv.size, ref_idx, slot_off | flag_ref32)
                            if sf.state == trusted.BlockStateNursery {
                                last_dirty_line = line
                            }
                        } else if sf.state == trusted.BlockStateNursery && line != last_dirty_line {
                            barrier.BarrierSlow(c, mut *env.s.bt, mut *env.s.bctx, mut *env.s.agent_cx, sv.idx, sv.size, ref_idx, slot_off | flag_ref32)
                            last_dirty_line = line
                        }
                    }
                }
                j = j +% 1
            }
            if !env.s.bt.CellWriteBytes(c, sv.idx, sv.size, dst_off, pack[0..Cast[int](tail_count) * stride]) {
                return runtime.InternalIn(env)
            }
        }
    } else {
        // Under `StressBarrierSlow`, initialize every slot through exact BR4 `fresh=true` barrier.
        var h_slow := runtime.HeapOf(mut *env.s)
        var ci: u32 = 0
        for ci < num_chunks {
            cw := elements.GetElement(&h_slow, Trunc[u32](self.val_temps.Load(&*env.vs, chunks_slot)), ci) else {
                return runtime.InternalIn(env)
            }
            c_idx := Trunc[u32](cw)
            c_sv := elements.ReadStore(&h_slow, c_idx)
            var j: u32 = 0
            for j < c_sv.len {
                elem := elements.ReadSlot(&h_slow, &c_sv, c_sv.start +% j) else {
                    return runtime.InternalIn(env)
                }
                if !elements.WriteSlot(mut h_slow, &sv, out_i, elem, true) {
                    return runtime.InternalIn(env)
                }
                out_i = out_i +% 1
                j = j +% 1
            }
            ci = ci +% 1
        }
        tb := Cast[int](tail_base)
        var j: u32 = 0
        for j < tail_count {
            elem := if (tail_ref_mask & (u64(1) << j)) != 0 {
                self.val_temps.Load(&*env.vs, tail_base +% u64(j))
            } else {
                self.val_buf[tb + Cast[int](j)]
            }
            if !elements.WriteSlot(mut h_slow, &sv, out_i, elem, true) {
                return runtime.InternalIn(env)
            }
            out_i = out_i +% 1
            j = j +% 1
        }
    }
    var h3 := runtime.HeapOf(mut *env.s)
    arr_idx := Trunc[u32](self.val_temps.Load(&*env.vs, final_slot))
    if !elements.InstallStore(mut h3, arr_idx, &sv) || !elements.SetArrayLengthField(mut h3, arr_idx, total_len) {
        return runtime.InternalIn(env)
    }
    return self.val_temps.Load(&*env.vs, final_slot)
}

/// Appends element `k` (stored in `val_temps[val_slot]`) onto the fresh array at `val_temps[arr_slot]`, writing
/// straight into the lattice store when capacity and kind already match, else delegating to `array.StoreElement`.
FastArrayPush(env: mut runtime.Env, vt: &runtime.Temps, arr_slot: u64, k: u32, val_slot: u64): word.Value {
    c := env.s.c
    bt := &*env.s.bt
    arr_idx := Trunc[u32](vt.Load(&*env.vs, arr_slot))
    v := vt.Load(&*env.vs, val_slot)
    if oh := bt.ReadCell(c, arr_idx, cage.ObjectHeaderBytes) {
        kind := oh.U8(cage.OffAux8) & cage.KindMask
        el_idx := oh.U32(cage.OffElements)
        if elements.IsLatticeKind(kind) && el_idx != 0 && elements.JoinCell(elements.CellOf(kind), elements.CellFor(v)) == elements.CellOf(kind) {
            if sh := bt.ReadCell(c, el_idx, elements.StoreHeaderBytes) {
                sv_len := sh.U32(elements.OffStoreLength)
                sv_cap := sh.U32(elements.OffStoreCapacity)
                sv_start := sh.U32(elements.OffStoreStart)
                if k == sv_len && u64(sv_start) +% u64(k) < u64(sv_cap) {
                    var sv := elements.StoreView(
                        idx: el_idx,
                        kind: kind,
                        len: sv_len,
                        cap: sv_cap,
                        start: sv_start,
                        size: elements.LatticeStoreBytes(kind, sv_cap),
                    )
                    var h := runtime.HeapOf(mut *env.s)
                    if elements.WriteSlot(mut h, &sv, sv_start +% k, vt.Load(&*env.vs, val_slot), false) && elements.SetStoreLength(&h, mut sv, k +% 1) && elements.SetArrayLengthField(mut h, Trunc[u32](vt.Load(&*env.vs, arr_slot)), k +% 1) {
                        return word.True
                    }
                    return runtime.InternalIn(env)
                }
            }
        }
    }
    return array.StoreElement(env, Trunc[u32](vt.Load(&*env.vs, arr_slot)), k, vt.Load(&*env.vs, val_slot))
}
