import oct_heap.trusted
import oct_heap.word
import oct_object.realm
import oct_object.shape
import oct_object.tuning
import runtime

// Fast non-reviver JSON `{...}` object parsing: 2-way `ShapeTemplate` predictive key matching (skipping key scanning,
// hashing, interning, and shape verification on repeated schemas), buffered inline object loop (`val_temps` + `val_buf`
// + `ref_mask`), and spilled/deep fallbacks.

/// Records a duplicate-free fast object schema (`kbase..kbase+count`, `count >= 2`) into the agent-persistent 2-way
/// `JsonShapeTemplate` cache so future objects starting with `key_buf[kbase]` skip scanning, hashing, interning, and shape verification.
Parser.RecordShapeTemplate(mut self, env: mut runtime.Env, kbase: int, count: u32, sid: u32) {
    if !self.use_cache || self.shape_stress || count < 2 || count > MaxFastObjProps {
        return
    }
    if env.jobs.json_parse_cache.tpl_bytes.Len() >= runtime.JsonMaxTplBytes {
        return
    }
    first_atom := self.key_buf[kbase]
    b := Cast[int](((first_atom ^ (first_atom >> 6)) & runtime.JsonShapeTplBucketMask) << 1)
    tpls := env.jobs.json_parse_cache.tpls.Items()
    if tpls[b].first_atom == first_atom && tpls[b].shape_id == sid {
        return
    }
    if tpls[b + 1].first_atom == first_atom && tpls[b + 1].shape_id == sid {
        return
    }
    n := Cast[int](count)
    atoms_base := env.jobs.json_parse_cache.tpl_atoms.Len()
    offs_base := env.jobs.json_parse_cache.tpl_offs.Len()
    bytes_before := env.jobs.json_parse_cache.tpl_bytes.Len()
    env.jobs.json_parse_cache.tpl_atoms.Push(first_atom) else {
        return
    }
    // Copy raw bytes of keys `1..n-1`, rejecting any key containing `"`, `\`, or `< 0x20` (escaped in JSON).
    for i in 1..n {
        atom := self.key_buf[kbase + i]
        env.jobs.json_parse_cache.tpl_atoms.Push(atom) else {
            env.jobs.json_parse_cache.tpl_atoms.Truncate(atoms_base)
            env.jobs.json_parse_cache.tpl_offs.Truncate(offs_base)
            env.jobs.json_parse_cache.tpl_bytes.Truncate(bytes_before)
            return
        }
        cl := env.s.Cells()
        span := cl.SpanOf(atom) else {
            env.jobs.json_parse_cache.tpl_atoms.Truncate(atoms_base)
            env.jobs.json_parse_cache.tpl_offs.Truncate(offs_base)
            env.jobs.json_parse_cache.tpl_bytes.Truncate(bytes_before)
            return
        }
        raw := cl.SpanBytes(span) else {
            env.jobs.json_parse_cache.tpl_atoms.Truncate(atoms_base)
            env.jobs.json_parse_cache.tpl_offs.Truncate(offs_base)
            env.jobs.json_parse_cache.tpl_bytes.Truncate(bytes_before)
            return
        }
        if ScanAsciiClean(raw, 0) != raw.Len() {
            env.jobs.json_parse_cache.tpl_atoms.Truncate(atoms_base)
            env.jobs.json_parse_cache.tpl_offs.Truncate(offs_base)
            env.jobs.json_parse_cache.tpl_bytes.Truncate(bytes_before)
            return
        }
        cur_off := Trunc[u32](Cast[u64](env.jobs.json_parse_cache.tpl_bytes.Len()))
        env.jobs.json_parse_cache.tpl_offs.Push(cur_off) else {
            env.jobs.json_parse_cache.tpl_atoms.Truncate(atoms_base)
            env.jobs.json_parse_cache.tpl_offs.Truncate(offs_base)
            env.jobs.json_parse_cache.tpl_bytes.Truncate(bytes_before)
            return
        }
        env.jobs.json_parse_cache.tpl_bytes.Extend(raw) else {
            env.jobs.json_parse_cache.tpl_atoms.Truncate(atoms_base)
            env.jobs.json_parse_cache.tpl_offs.Truncate(offs_base)
            env.jobs.json_parse_cache.tpl_bytes.Truncate(bytes_before)
            return
        }
    }
    end_off := Trunc[u32](Cast[u64](env.jobs.json_parse_cache.tpl_bytes.Len()))
    env.jobs.json_parse_cache.tpl_offs.Push(end_off) else {
        env.jobs.json_parse_cache.tpl_atoms.Truncate(atoms_base)
        env.jobs.json_parse_cache.tpl_offs.Truncate(offs_base)
        env.jobs.json_parse_cache.tpl_bytes.Truncate(bytes_before)
        return
    }
    if env.jobs.json_parse_cache.tpl_bytes.Len() > runtime.JsonMaxTplBytes {
        env.jobs.json_parse_cache.tpl_atoms.Truncate(atoms_base)
        env.jobs.json_parse_cache.tpl_offs.Truncate(offs_base)
        env.jobs.json_parse_cache.tpl_bytes.Truncate(bytes_before)
        return
    }
    tpls_mut := env.jobs.json_parse_cache.tpls.ItemsMut()
    way := if tpls_mut[b].first_atom == 0 { b } else if tpls_mut[b + 1].first_atom == 0 { b + 1 } else { b }
    tpls_mut[way] = runtime.JsonShapeTemplate(
        first_atom: first_atom,
        shape_id: sid,
        prop_count: Trunc[u16](count),
        atoms_base: Trunc[u32](Cast[u64](atoms_base)),
        offs_base: Trunc[u32](Cast[u64](offs_base)),
    )
}

/// Resolves the final fast shape id for `keys = self.key_buf[kbase..kbase+count]` via `env.jobs.json_parse_cache` or transitions,
/// returning `none` if `DictMaxChildren` or `ShapeStress` requires falling back to `GenericDefineNamed`.
Parser.ResolveFastShape(mut self, env: mut runtime.Env, kbase: int, count: u32, seq_hash: u32): ?u32 {
    if count == 0 {
        return self.ObjRootShape(env, 0, 4)
    }
    if self.shape_stress || count > MaxFastObjProps {
        return none
    }
    b := ObjInlineBucket(count)
    root_sid := self.ObjRootShape(env, b.idx, b.cap) else {
        return none
    }
    keys := self.key_buf[kbase..kbase + Cast[int](count)]
    slot := Cast[int]((seq_hash ^ (seq_hash >> 7)) & runtime.JsonShapeCacheMask)
    if self.use_cache {
        e := env.jobs.json_parse_cache.shape_cache.Items()[slot]
        if e.shape_id != 0 && e.seq_hash == seq_hash && u32(e.prop_count) == count {
            rec := env.ss.GetShape(e.shape_id)
            if rec.IsValid() && rec.prop_count == e.prop_count && rec.realm_subspace == env.realm.Subspace() {
                var matched := true
                var i: u32 = 0
                for i < count {
                    if shape.DescriptorKey(rec.descriptors.At(i)) != keys[Cast[int](i)] {
                        matched = false
                        break
                    }
                    i = i +% 1
                }
                if matched {
                    return some(e.shape_id)
                }
            }
        }
    }
    var sid := root_sid
    var i: u32 = 0
    for i < count {
        edge := trusted.ShapeEdge(kind: shape.EdgeAddData, attrs: shape.AttrDefaultData, key: u64(keys[Cast[int](i)]))
        if next := env.ss.LookupTransition(none, sid, edge, false) {
            sid = next
        } else {
            if env.ss.ChildCount(sid) >= tuning.DictMaxChildren {
                return none
            }
            sid = env.ss.Transition(none, sid, edge, false) else {
                return none
            }
        }
        i = i +% 1
    }
    if self.use_cache {
        env.jobs.json_parse_cache.shape_cache.ItemsMut()[slot] = runtime.JsonShapeCacheEntry(seq_hash: seq_hash, prop_count: Trunc[u16](count), shape_id: sid)
    }
    return some(sid)
}

/// Copies `matched` predicted template atoms into `self.key_buf[kbase..]` and computes `(seen_mask, seq_hash)` for
/// seamless handoff from `JsonShapeTemplate` prediction to the general `ObjectFast` loop or early materialization.
Parser.SeedFromTemplate(mut self, env: &runtime.Env, tpl: runtime.JsonShapeTemplate, kbase: int, matched: u32): OutOfMemory!(seen: u64, hash: u32) {
    self.key_sp = kbase
    ab := Cast[int](tpl.atoms_base)
    atoms := env.jobs.json_parse_cache.tpl_atoms.Items()
    var seen: u64 = 0
    var h: u32 = 0x811C_9DC5
    var i: u32 = 0
    for i < matched {
        atom := atoms[ab + Cast[int](i)]
        try self.PushKey(atom)
        seen = seen | (u64(1) << ((atom ^ (atom >> 6)) & 63))
        h = (h ^ atom) *% 0x9E37_79B1
        i = i +% 1
    }
    return (seen: seen, hash: h)
}

/// Parses a JSON `{...}` object without a reviver: tries 2-way `ShapeTemplate` predictive key matching after key 0
/// (skipping key scanning, hashing, interning, and shape verification on repeated schemas), falling back seamlessly to
/// the general buffered loop (`val_temps` + `val_buf` + `ref_mask`) or spilled `GenericDefineNamed`.
Parser.ObjectFast(mut self, env: mut runtime.Env, depth: u32): word.Value {
    if (depth & 7) == 7 && !HasStackRoom(&*env, NestReserveBytes) {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Maximum call stack size exceeded")
    }
    self.pos += 1
    n := self.buf.Len()
    if self.pos < n && self.buf[self.pos] <= 0x20 {
        self.pos = SkipWsFast(self.buf, self.pos)
    }
    if self.pos >= n {
        return self.Bad(env)
    }
    if self.buf[self.pos] == 0x7D {
        self.pos += 1
        return self.MaterializeObject(env, self.val_sp, self.key_sp, 0, 0, 0)
    }
    if self.val_sp + 2 >= Cast[u64](self.val_buf.Len()) {
        return self.ObjectDeepSlow(env, depth)
    }
    vbase := self.val_sp
    kbase := self.key_sp
    // Parse property 0 first to look up a matching `ShapeTemplate` before entering the general loop.
    if self.buf[self.pos] != 0x22 {
        return self.Bad(env)
    }
    self.pos += 1
    k0 := self.ParseStringKey(env) else {
        return word.Exc
    }
    if self.pos < n && self.buf[self.pos] == 0x3A {
        self.pos += 1
    } else {
        col := self.Expect(env, 0x3A)
        if col >= word.Exc {
            return col
        }
    }
    v0 := self.ValueFast(env, depth +% 1)
    if v0 >= word.Exc {
        return v0
    }
    if k0.is_index {
        self.val_temps.Store(mut *env.vs, vbase, v0)
        self.val_sp = vbase +% 1
        obj := runtime.OrdinaryCreateFromConstructor(env, word.Undefined, realm.IntrinsicId.ObjectProto)
        if obj >= word.Exc {
            self.PopValTemps(mut *env.vs, vbase)
            return obj
        }
        parked := self.val_temps.Load(&*env.vs, vbase)
        self.val_temps.Store(mut *env.vs, vbase, obj)
        self.val_temps.Store(mut *env.vs, vbase +% 1, parked)
        self.val_sp = vbase +% 2
        d := runtime.GenericDefineNamed(env, self.val_temps.Load(&*env.vs, vbase), k0.atom, self.val_temps.Load(&*env.vs, vbase +% 1))
        self.PopValTemps(mut *env.vs, vbase +% 1)
        if d >= word.Exc {
            self.PopValTemps(mut *env.vs, vbase)
            return d
        }
        return self.ObjectFinishSlow(env, vbase, depth)
    }
    var ref_mask: u64 = 0
    self.StoreChild(mut *env.vs, vbase, 0, v0, mut ref_mask)
    self.val_sp = vbase +% 1
    if self.pos < n && self.buf[self.pos] <= 0x20 {
        self.pos = SkipWsFast(self.buf, self.pos)
    }
    if self.pos >= n {
        self.PopValTempsMasked(mut *env.vs, vbase, ref_mask)
        return self.Bad(env)
    }
    sep0 := self.buf[self.pos]
    self.pos += 1
    if sep0 == 0x7D {
        self.PushKey(k0.atom) else {
            self.PopValTempsMasked(mut *env.vs, vbase, ref_mask)
            return runtime.InternalIn(env)
        }
        h0 := (u32(0x811C_9DC5) ^ k0.atom) *% 0x9E37_79B1
        res := self.MaterializeObject(env, vbase, kbase, 1, ref_mask, h0)
        self.PopValTempsMasked(mut *env.vs, vbase, ref_mask)
        self.key_sp = kbase
        return res
    }
    if sep0 != 0x2C {
        self.pos -= 1
        self.PopValTempsMasked(mut *env.vs, vbase, ref_mask)
        return self.Bad(env)
    }
    // Probe agent-persistent 2-way `JsonShapeTemplate` cache on key 0's atom for predicted keys `1..prop_count-1`.
    var count: u32 = 1
    var seen_mask: u64 = 0
    var seq_hash: u32 = 0
    var seeded := false
    if self.use_cache && !self.shape_stress {
        tb := Cast[int](((k0.atom ^ (k0.atom >> 6)) & runtime.JsonShapeTplBucketMask) << 1)
        tpls := env.jobs.json_parse_cache.tpls.Items()
        var hit_way := -1
        if tpls[tb].first_atom == k0.atom && tpls[tb].shape_id != 0 {
            hit_way = tb
        } else if tpls[tb + 1].first_atom == k0.atom && tpls[tb + 1].shape_id != 0 {
            hit_way = tb + 1
        }
        if hit_way >= 0 {
            tpl := tpls[hit_way]
            tcount := u32(tpl.prop_count)
            if vbase +% u64(tcount) +% 2 <= Cast[u64](self.val_buf.Len()) {
                ob := Cast[int](tpl.offs_base)
                var idx: u32 = 1
                var matched_all := true
                for idx < tcount {
                    if self.pos < n && self.buf[self.pos] <= 0x20 {
                        self.pos = SkipWsFast(self.buf, self.pos)
                    }
                    if self.pos >= n || self.buf[self.pos] != 0x22 {
                        matched_all = false
                        break
                    }
                    offs := env.jobs.json_parse_cache.tpl_offs.Items()
                    tbytes := env.jobs.json_parse_cache.tpl_bytes.Items()
                    off_i := ob + Cast[int](idx)
                    if off_i >= offs.Len() {
                        matched_all = false
                        break
                    }
                    ko0 := Cast[int](offs[off_i - 1])
                    ko1 := Cast[int](offs[off_i])
                    if ko1 > tbytes.Len() || ko0 > ko1 {
                        matched_all = false
                        break
                    }
                    klen := ko1 - ko0
                    if self.pos + 1 + klen >= n || self.buf[self.pos + 1 + klen] != 0x22 {
                        matched_all = false
                        break
                    }
                    if !BytesEqFast(self.buf[self.pos + 1..self.pos + 1 + klen], tbytes[ko0..ko1]) {
                        matched_all = false
                        break
                    }
                    self.pos += 2 + klen
                    if self.pos < n && self.buf[self.pos] == 0x3A {
                        self.pos += 1
                    } else {
                        col := self.Expect(env, 0x3A)
                        if col >= word.Exc {
                            self.PopValTempsMasked(mut *env.vs, vbase, ref_mask)
                            return col
                        }
                    }
                    v := self.ValueFast(env, depth +% 1)
                    if v >= word.Exc {
                        self.PopValTempsMasked(mut *env.vs, vbase, ref_mask)
                        return v
                    }
                    self.StoreChild(mut *env.vs, vbase +% u64(idx), idx, v, mut ref_mask)
                    idx = idx +% 1
                    self.val_sp = vbase +% u64(idx)
                    if self.pos < n && self.buf[self.pos] <= 0x20 {
                        self.pos = SkipWsFast(self.buf, self.pos)
                    }
                    if self.pos >= n {
                        self.PopValTempsMasked(mut *env.vs, vbase, ref_mask)
                        return self.Bad(env)
                    }
                    sep := self.buf[self.pos]
                    self.pos += 1
                    if idx == tcount {
                        if sep == 0x7D {
                            // Full `JsonShapeTemplate` hit: allocate directly with known `tpl.shape_id`!
                            if tcount <= 16 {
                                res := AllocFastObj16(env, &self.val_temps, self.val_buf[..], vbase, tcount, ref_mask, tpl.shape_id)
                                self.PopValTempsMasked(mut *env.vs, vbase, ref_mask)
                                return res
                            }
                            res := AllocFastObj64(env, &self.val_temps, self.val_buf[..], vbase, tcount, ref_mask, tpl.shape_id)
                            self.PopValTempsMasked(mut *env.vs, vbase, ref_mask)
                            return res
                        }
                        if sep == 0x2C {
                            // Longer object sharing this prefix: hand off to the general loop.
                            matched_all = false
                            break
                        }
                        self.pos -= 1
                        self.PopValTempsMasked(mut *env.vs, vbase, ref_mask)
                        return self.Bad(env)
                    }
                    if sep == 0x7D {
                        // Shorter object matching prefix `0..idx-1`: materialize exact `idx`-property object.
                        st := self.SeedFromTemplate(&*env, tpl, kbase, idx) else {
                            self.PopValTempsMasked(mut *env.vs, vbase, ref_mask)
                            return runtime.InternalIn(env)
                        }
                        res := self.MaterializeObject(env, vbase, kbase, idx, ref_mask, st.hash)
                        self.PopValTempsMasked(mut *env.vs, vbase, ref_mask)
                        self.key_sp = kbase
                        return res
                    }
                    if sep != 0x2C {
                        self.pos -= 1
                        self.PopValTempsMasked(mut *env.vs, vbase, ref_mask)
                        return self.Bad(env)
                    }
                }
                if !matched_all {
                    st := self.SeedFromTemplate(&*env, tpl, kbase, idx) else {
                        self.PopValTempsMasked(mut *env.vs, vbase, ref_mask)
                        return runtime.InternalIn(env)
                    }
                    count = idx
                    seen_mask = st.seen
                    seq_hash = st.hash
                    seeded = true
                }
            }
        }
    }
    if !seeded {
        self.PushKey(k0.atom) else {
            self.PopValTempsMasked(mut *env.vs, vbase, ref_mask)
            return runtime.InternalIn(env)
        }
        seen_mask = u64(1) << ((k0.atom ^ (k0.atom >> 6)) & 63)
        seq_hash = (u32(0x811C_9DC5) ^ k0.atom) *% 0x9E37_79B1
    }
    return self.ObjectFastLoop(env, depth, vbase, kbase, count, seen_mask, seq_hash, ref_mask)
}

/// General buffered property loop for `ObjectFast` (handles arbitrary schemas, duplicates, spills, and index keys).
Parser.ObjectFastLoop(
    mut self,
    env: mut runtime.Env,
    depth: u32,
    vbase: u64,
    kbase: int,
    count0: u32,
    seen0: u64,
    hash0: u32,
    ref_mask0: u64,
): word.Value {
    n := self.buf.Len()
    var count := count0
    var seen_mask := seen0
    var seq_hash := hash0
    var ref_mask := ref_mask0
    for {
        if self.pos < n && self.buf[self.pos] <= 0x20 {
            self.pos = SkipWsFast(self.buf, self.pos)
        }
        if self.pos >= n || self.buf[self.pos] != 0x22 {
            self.PopValTempsMasked(mut *env.vs, vbase, ref_mask)
            self.key_sp = kbase
            return self.Bad(env)
        }
        self.pos += 1
        kinfo := self.ParseStringKey(env) else {
            self.PopValTempsMasked(mut *env.vs, vbase, ref_mask)
            self.key_sp = kbase
            return word.Exc
        }
        if self.pos < n && self.buf[self.pos] == 0x3A {
            self.pos += 1
        } else {
            col := self.Expect(env, 0x3A)
            if col >= word.Exc {
                self.PopValTempsMasked(mut *env.vs, vbase, ref_mask)
                self.key_sp = kbase
                return col
            }
        }
        v := self.ValueFast(env, depth +% 1)
        if v >= word.Exc {
            self.PopValTempsMasked(mut *env.vs, vbase, ref_mask)
            self.key_sp = kbase
            return v
        }
        // Spill to a live object on array-index key (PR1), >64 unique properties, or `val_temps` capacity.
        if kinfo.is_index || count >= MaxFastObjProps || self.val_sp + 1 >= Cast[u64](self.val_buf.Len()) {
            park := self.val_sp
            self.val_temps.Store(mut *env.vs, park, v)
            self.val_sp = park +% 1
            obj := self.MaterializeObject(env, vbase, kbase, count, ref_mask, seq_hash)
            if obj >= word.Exc {
                self.val_temps.Store(mut *env.vs, park, word.Undefined)
                self.PopValTempsMasked(mut *env.vs, vbase, ref_mask)
                self.key_sp = kbase
                return obj
            }
            parked_v := self.val_temps.Load(&*env.vs, park)
            self.val_temps.Store(mut *env.vs, park, word.Undefined)
            self.PopValTempsMasked(mut *env.vs, vbase, ref_mask)
            self.val_temps.Store(mut *env.vs, vbase, obj)
            self.val_temps.Store(mut *env.vs, vbase +% 1, parked_v)
            self.val_sp = vbase +% 2
            self.key_sp = kbase
            d := runtime.GenericDefineNamed(env, self.val_temps.Load(&*env.vs, vbase), kinfo.atom, self.val_temps.Load(&*env.vs, vbase +% 1))
            self.PopValTemps(mut *env.vs, vbase +% 1)
            if d >= word.Exc {
                self.PopValTemps(mut *env.vs, vbase)
                return d
            }
            return self.ObjectFinishSlow(env, vbase, depth)
        }
        // Check duplicate key via 64-bit bloom filter (last wins, keeping first-insertion key order).
        atom := kinfo.atom
        bit := u64(1) << ((atom ^ (atom >> 6)) & 63)
        var dup_at: int = -1
        if (seen_mask & bit) != 0 {
            var j: u32 = 0
            for j < count {
                if self.key_buf[kbase + Cast[int](j)] == atom {
                    dup_at = Cast[int](j)
                    break
                }
                j = j +% 1
            }
        }
        if dup_at >= 0 {
            self.StoreChild(mut *env.vs, vbase +% Cast[u64](dup_at), Trunc[u32](Cast[u64](dup_at)), v, mut ref_mask)
        } else {
            seen_mask = seen_mask | bit
            seq_hash = (seq_hash ^ atom) *% 0x9E37_79B1
            self.PushKey(atom) else {
                self.PopValTempsMasked(mut *env.vs, vbase, ref_mask)
                self.key_sp = kbase
                return runtime.InternalIn(env)
            }
            self.StoreChild(mut *env.vs, vbase +% u64(count), count, v, mut ref_mask)
            count = count +% 1
            self.val_sp = vbase +% u64(count)
        }
        if self.pos < n && self.buf[self.pos] <= 0x20 {
            self.pos = SkipWsFast(self.buf, self.pos)
        }
        if self.pos >= n {
            self.PopValTempsMasked(mut *env.vs, vbase, ref_mask)
            self.key_sp = kbase
            return self.Bad(env)
        }
        next := self.buf[self.pos]
        self.pos += 1
        if next == 0x7D {
            res := self.MaterializeObject(env, vbase, kbase, count, ref_mask, seq_hash)
            self.PopValTempsMasked(mut *env.vs, vbase, ref_mask)
            self.key_sp = kbase
            return res
        }
        if next != 0x2C {
            self.pos -= 1
            self.PopValTempsMasked(mut *env.vs, vbase, ref_mask)
            self.key_sp = kbase
            return self.Bad(env)
        }
    }
}

/// Finishes parsing a spilled object rooted at `self.val_temps[obj_slot]` after a member was already defined.
Parser.ObjectFinishSlow(mut self, env: mut runtime.Env, obj_slot: u64, depth: u32): word.Value {
    for {
        next := self.SkipWs() else {
            self.PopValTemps(mut *env.vs, obj_slot)
            return self.Bad(env)
        }
        self.pos += 1
        if next == 0x7D {
            res := self.val_temps.Load(&*env.vs, obj_slot)
            self.PopValTemps(mut *env.vs, obj_slot)
            return res
        }
        if next != 0x2C {
            self.pos -= 1
            self.PopValTemps(mut *env.vs, obj_slot)
            return self.Bad(env)
        }
        qc := self.SkipWs() else {
            self.PopValTemps(mut *env.vs, obj_slot)
            return self.Bad(env)
        }
        if qc != 0x22 {
            self.PopValTemps(mut *env.vs, obj_slot)
            return self.Bad(env)
        }
        self.pos += 1
        kinfo := self.ParseStringKey(env) else {
            self.PopValTemps(mut *env.vs, obj_slot)
            return word.Exc
        }
        col := self.Expect(env, 0x3A)
        if col >= word.Exc {
            self.PopValTemps(mut *env.vs, obj_slot)
            return col
        }
        v := self.ValueFast(env, depth +% 1)
        if v >= word.Exc {
            self.PopValTemps(mut *env.vs, obj_slot)
            return v
        }
        d := runtime.GenericDefineNamed(env, self.val_temps.Load(&*env.vs, obj_slot), kinfo.atom, v)
        if d >= word.Exc {
            self.PopValTemps(mut *env.vs, obj_slot)
            return d
        }
    }
}

/// Deep-nesting fallback when `val_temps` has no room left: reserves 1 temporary on the VM stack for the object.
Parser.ObjectDeepSlow(mut self, env: mut runtime.Env, depth: u32): word.Value {
    t := runtime.Reserve(env, self.fp, 0, 1) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    obj := runtime.OrdinaryCreateFromConstructor(env, word.Undefined, realm.IntrinsicId.ObjectProto)
    if obj >= word.Exc {
        return obj
    }
    t.Store(mut *env.vs, 0, obj)
    for {
        qc := self.SkipWs() else {
            return self.Bad(env)
        }
        if qc != 0x22 {
            return self.Bad(env)
        }
        self.pos += 1
        kinfo := self.ParseStringKey(env) else {
            return word.Exc
        }
        col := self.Expect(env, 0x3A)
        if col >= word.Exc {
            return col
        }
        v := self.ValueFast(env, depth +% 1)
        if v >= word.Exc {
            return v
        }
        d := runtime.GenericDefineNamed(env, t.Load(&*env.vs, 0), kinfo.atom, v)
        if d >= word.Exc {
            return d
        }
        next := self.SkipWs() else {
            return self.Bad(env)
        }
        self.pos += 1
        if next == 0x7D {
            return t.Load(&*env.vs, 0)
        }
        if next != 0x2C {
            self.pos -= 1
            return self.Bad(env)
        }
    }
}
