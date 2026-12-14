// Direct pre-shaped object allocation and shape-layout inspection.
// Enables single-pass SIMD-to-Shape ingress and SQL row hydration (zero dynamic property transitions, immediate
// monomorphic IC hits on first JS property read) as well as shape-cached recursive named response projection
// (`actual_oct_shape_id -> slot offsets`) — zero `unsafe` blocks, 100% moving-GC & CS38 rooted.

import oct_exec.runtime
import oct_heap.cage
import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import oct_object.elements
import oct_object.exotic
import oct_object.prop
import oct_object.realm
import oct_object.shape
import oct_object.string
import oct_object.symbol
import oct_object.tuning
import oct_platform.vm

/// Maximum inline property slot count supported by `Inside.PrebuildObjectShape` / `Inside.AllocShapedObject` (`64`).
export const MaxShapedObjectInlineSlots: u32 = u32(shape.MaxInlineCap)

/// One own property descriptor inside an inspected JS object shape.
export struct ShapedFieldDesc {
    /// Interned property key atom or symbol cell index.
    export key_atom: u32
    /// Property storage slot index (`< inline_cap` = inline slot; `>= inline_cap` = overflow slot `slot - inline_cap`).
    export slot: u16
    /// Effective property attribute bitmask (`shape.AttrWritable | AttrEnumerable | AttrConfigurable | ...`).
    export attrs: u8
    /// True when the property is an accessor (getter/setter) rather than a direct data slot.
    export is_accessor: bool
    /// True when the property is enumerable (`JSON.stringify` / `Object.keys` / named projection visibility).
    export is_enumerable: bool
    /// True when `key_atom` names a JS Symbol rather than a String atom.
    export is_symbol: bool
}

/// Summary of a JS shape's own-property layout for shape-cached projection.
export struct ObjectShapeLayout {
    export shape_id: u32
    export instance_type: u16
    export inline_cap: u8
    export internal_words: u8
    export prop_count: u16
    export is_dictionary: bool
    export is_exotic_get: bool
    export is_ordinary_plain: bool
    export has_accessors: bool
    /// True iff the shape's `[[Prototype]]` resolves to the active realm's `%Object.prototype%`.
    export is_default_object_proto: bool
    /// True iff the shape's `[[Prototype]]` is `null` (`Object.create(null)`).
    export is_null_proto: bool
}

const EmptyCallArgs: [0]word.Value = []

// Shape flags disqualifying relaxed direct/fast own-slot reads (`B-3`: SharedStruct carries `ShapeFlagNoTransitions`
// and requires Acquire-fenced field reads via `ReadObjectOwnPropertyByName` / `SharedGetOwnProperty`).
const BadFastReadShapeFlags: u16 = shape.ShapeFlagDictionary | shape.ShapeFlagExoticGet | shape.ShapeFlagIntegerIndexed | shape.ShapeFlagNoTransitions

// Matches `JSON.parse`'s inline capacity buckets (`4 / 8 / 16 / 32 / 64`) so pre-shaped objects share shapes with literals/JSON.
ShapedInlineBucket(count: u32): u8 {
    if count <= 4 {
        return 4
    }
    if count <= 8 {
        return 8
    }
    if count <= 16 {
        return 16
    }
    if count <= 32 {
        return 32
    }
    return shape.MaxInlineCap
}

// Strict V1/V2/V4/V7 validation: only canonical boxed doubles, Int32, undefined/null/booleans, and
// clean-tagged reference words whose cage index lies past the null guard region (`cage.NullRegionSize >> 3`).
IsValidJsSlotValue(w: word.Value): bool {
    if word.IsValidBoxedDouble(w) || word.IsInt32(w) {
        return true
    }
    if word.IsUndefinedOrNull(w) || word.IsBoolean(w) {
        return true
    }
    if word.IsObject(w) || word.IsString(w) || word.IsSymbol(w) || word.IsBigInt(w) {
        return u64(word.RefIndex(w)) >= (cage.NullRegionSize >> 3)
    }
    return false
}

// Reads own data slot `slot_index` from validated non-dictionary object cell `obj_idx` with shape record `rec`.
ReadObjDataSlotFromReader(env: &runtime.Env, or0: &trusted.CellReader, rec: &trusted.ShapeRecord, slot_index: u32): ?word.Value {
    int_words := u32(rec.internal_words)
    inline_cap := u32(rec.inline_cap)
    obj_size := cell.ObjectCellSize(int_words, inline_cap)
    or := or0.Resize(obj_size) else {
        return none
    }
    if slot_index < inline_cap {
        return some(or.Value(cell.InlineSlotOffset(int_words, slot_index)))
    }
    ov_idx := or.U32(cage.OffOverflow)
    if ov_idx == 0 {
        return none
    }
    ov_h := env.s.bt.ReadCell(env.s.c, ov_idx, cell.OverflowHeaderBytes) else {
        return none
    }
    ov_cap := ov_h.U32(cell.OffOverflowCap)
    ov_slot := slot_index -% inline_cap
    if ov_slot >= ov_cap {
        return none
    }
    ov_r := ov_h.Resize(cell.OverflowCellSize(ov_cap)) else {
        return none
    }
    return some(ov_r.Value(cell.OverflowSlotOffset(ov_slot)))
}

ReadObjDataSlot(env: &runtime.Env, obj_idx: u32, rec: &trusted.ShapeRecord, slot_index: u32): ?word.Value {
    int_words := u32(rec.internal_words)
    inline_cap := u32(rec.inline_cap)
    obj_size := cell.ObjectCellSize(int_words, inline_cap)
    or0 := env.s.bt.ReadCell(env.s.c, obj_idx, obj_size) else {
        return none
    }
    return ReadObjDataSlotFromReader(env, &or0, rec, slot_index)
}

/// Interns UTF-8 property key `name` in this agent's `AtomTable` and returns its pinned cluster `atom_id`.
export Inside.InternAtom(mut self, name: str): vm.Error!u32 {
    atom := self.env.s.InternBytes(self.env.atoms, name.AsBytes()) else err {
        match err {
            OutOfMemory { fail OutOfMemory }
            _ { fail vm.RangeError }
        }
    }
    return atom
}

/// Returns a zero-copy borrowed byte view of interned string atom `atom_id`, or `none` if invalid/non-flat.
export Inside.AtomUtf8Bytes(&self, atom_id: u32): ?[]u8 from self {
    if atom_id == 0 {
        return none
    }
    cl := self.env.s.Cells()
    span := cl.SpanOf(atom_id) else {
        return none
    }
    return cl.SpanBytes(span)
}

/// Pre-interns every name in `field_names` and walks `%Object.prototype%` transitions once in `ShapeSpace` to produce
/// an immutable ordinary-object shape `(shape_id, inline_cap)` with inline data slots `0..field_names.Len()-1`.
/// Rejects `field_names.Len() > MaxShapedObjectInlineSlots` (64), duplicate property names (`S13`), and canonical
/// array-index strings such as `"0"` or `"42"` (`PR1`) cleanly with `vm.RangeError`.
/// For `> 8` properties, eagerly builds the shape's `OwnKeyTable` (`S14`) for O(1) JS property lookup.
export Inside.PrebuildObjectShapeInfo(mut self, field_names: []str): vm.Error!(shape_id: u32, inline_cap: u8) {
    runtime.NotePublicMutatorActivity(&self.env)
    n := field_names.Len()
    if n > Cast[int](shape.MaxInlineCap) {
        fail vm.RangeError
    }
    count := Cast[u32](n)
    inline_cap := ShapedInlineBucket(count)
    var atoms: [64]u32 = [0; 64]
    var hashes: [64]u32 = [0; 64]
    for i in 0..n {
        atom := self.env.s.InternBytes(self.env.atoms, field_names[i].AsBytes()) else err {
            match err {
                OutOfMemory { fail OutOfMemory }
                _ { fail vm.RangeError }
            }
        }
        cl := self.env.s.Cells()
        // PR1: canonical array indices live in elements storage, never ordinary shape descriptors.
        if (cl.Flags(atom) & string.FlagArrayIndex) != 0 {
            fail vm.RangeError
        }
        // S13: reject duplicate property names within a single shape.
        for j in 0..i {
            if atoms[j] == atom {
                fail vm.RangeError
            }
        }
        atoms[i] = atom
        hashes[i] = cl.HashField(atom)
    }
    root_sid := try self.env.ss.GetOrCreateRootShape(
        none,
        shape.MakeRootShapeKey(
            cell.InstanceOrdinary,
            realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto),
            inline_cap,
            0,
            self.env.realm.Subspace(),
            0,
        ),
    )
    var sid := root_sid
    for i in 0..n {
        sid = try self.env.ss.AddDataProperty(sid, atoms[i], shape.AttrDefaultData)
    }
    if count > u32(tuning.ShapeLinearLookupLimit) {
        _ = try self.env.ss.BuildOwnKeyTable(sid, hashes[0..n])
    }
    return (shape_id: sid, inline_cap: inline_cap)
}

/// Prebuilds an immutable ordinary-object shape from `%Object.prototype%` with inline slots `0..field_names.Len()-1`
/// and returns its `shape_id: u32`. Convenience wrapper over `PrebuildObjectShapeInfo`.
export Inside.PrebuildObjectShape(mut self, field_names: []str): vm.Error!u32 {
    info := try self.PrebuildObjectShapeInfo(field_names)
    return info.shape_id
}

// Writes inline slots `0..count` and `undefined` padding `count..inline_cap` into freshly allocated `idx`.
// When `t_opt` is `some(t)`, loads slot values from `t[0..count]` (reloaded after moving GC); else reads `prim_slots`.
InitShapedObjectCell(
    env: mut runtime.Env,
    idx: u32,
    size: u64,
    count: u32,
    inline_cap: u32,
    t_opt: ?&runtime.Temps,
    prim_slots: []word.Value,
): vm.Error!word.Value {
    open := env.s.nursery.OpenBlock()
    if open != 0 && (idx >> 12) == open {
        bounds := env.s.nursery.OpenBounds(&*env.s.agent_cx)
        c := env.s.c
        if !c.InitWord1(bounds, idx, size, 0, 0) {
            fail vm.RangeError
        }
        var i: u32 = 0
        for i < count {
            w := if t := t_opt { t.Load(&*env.vs, u64(i)) } else { prim_slots[Cast[int](i)] }
            if !c.InitValueSlot(bounds, idx, size, 16 +% (u64(i) << 3), w) {
                fail vm.RangeError
            }
            i = i +% 1
        }
        for i < inline_cap {
            if !c.InitValueSlot(bounds, idx, size, 16 +% (u64(i) << 3), word.Undefined) {
                fail vm.RangeError
            }
            i = i +% 1
        }
        return word.EncodeObjectUnchecked(idx)
    }
    // Non-open-nursery / old-space fallback: initialize via BR4 generational write barriers (`h2.InitValue`).
    var h2 := runtime.HeapOf(mut *env.s)
    if !h2.Blocks().CellInitWord1(h2.Cage(), idx, size, 0, 0) {
        fail vm.RangeError
    }
    var off: u64 = 16
    var i: u32 = 0
    for i < count {
        w := if t := t_opt { t.Load(&*env.vs, u64(i)) } else { prim_slots[Cast[int](i)] }
        if !h2.InitValue(idx, size, off, w) {
            fail vm.RangeError
        }
        off = off +% 8
        i = i +% 1
    }
    for i < inline_cap {
        if !h2.InitValue(idx, size, off, word.Undefined) {
            fail vm.RangeError
        }
        off = off +% 8
        i = i +% 1
    }
    return word.EncodeObjectUnchecked(idx)
}

/// Allocates ONE pre-shaped ordinary JS object with `shape_id` and populates inline slots `0..slots.Len()-1` directly,
/// performing ZERO dynamic property transitions.
/// Validates `shape_id` is a valid non-dictionary ordinary object shape in the current realm with `internal_words == 0`,
/// `prop_count == slots.Len() <= inline_cap <= 64`, all descriptors mapped to data slots `0..N-1`, and all slot values
/// valid JS words. Roots reference-bearing `slots` on `env.vs` across allocation (moving-GC / CS38 safe) and emits BR4
/// write barriers whenever allocation lands outside the open nursery block.
export Inside.AllocShapedObject(mut self, shape_id: u32, slots: []word.Value): vm.Error!word.Value {
    runtime.NotePublicMutatorActivity(&self.env)
    r := self.env.ss.Table().RefExact(shape_id) else {
        fail vm.RangeError
    }
    rec := r.Record()
    if !rec.IsValid() || rec.instance_type != cell.InstanceOrdinary || rec.internal_words != 0 {
        fail vm.RangeError
    }
    if rec.realm_subspace != self.env.realm.Subspace() {
        fail vm.RangeError
    }
    if rec.owner != 0 && rec.owner != self.env.realm.AgentId() {
        fail vm.RangeError
    }
    bad_flags := shape.ShapeFlagDictionary |
        shape.ShapeFlagExoticGet |
        shape.ShapeFlagCallable |
        shape.ShapeFlagConstructor |
        shape.ShapeFlagIsPrototype |
        shape.ShapeFlagIntegerIndexed |
        shape.ShapeFlagHasPrivate |
        shape.ShapeFlagIsHtmlDda |
        shape.ShapeFlagNoTransitions
    if (rec.flags & bad_flags) != 0 {
        fail vm.RangeError
    }
    n := slots.Len()
    if n > Cast[int](shape.MaxInlineCap) {
        fail vm.RangeError
    }
    count := Cast[u32](n)
    inline_cap := u32(rec.inline_cap)
    if count != u32(rec.prop_count) || count > inline_cap || inline_cap > u32(shape.MaxInlineCap) {
        fail vm.RangeError
    }
    var di: u32 = 0
    for di < count {
        d := rec.descriptors.At(di)
        attrs := shape.DescriptorAttrs(d)
        if (attrs & (shape.AttrAccessor | shape.AttrPrivate)) != 0 || shape.DescriptorSlot(d) != di {
            fail vm.RangeError
        }
        di = di +% 1
    }
    var has_refs := false
    for i in 0..n {
        v := slots[i]
        if !IsValidJsSlotValue(v) {
            fail vm.RangeError
        }
        if word.IsReference(v) {
            has_refs = true
        }
    }
    size := cell.ObjectCellSize(0, inline_cap)
    if has_refs {
        t := runtime.ReserveTopWith(mut self.env, slots) else {
            fail OutOfMemory
        }
        defer runtime.Release(mut self.env, t)
        var h := runtime.HeapOf(mut *self.env.s)
        idx := try h.Alloc(size, shape_id, elements.KindPackedInt32)
        return try InitShapedObjectCell(mut self.env, idx, size, count, inline_cap, some(&t), &EmptyCallArgs)
    }
    var h := runtime.HeapOf(mut *self.env.s)
    idx := try h.Alloc(size, shape_id, elements.KindPackedInt32)
    return try InitShapedObjectCell(mut self.env, idx, size, count, inline_cap, none, slots)
}

/// Returns the current `shape_id` of JS object `val`, or `none` if `val` is not an object.
export Inside.ObjectShapeId(&self, val: word.Value): ?u32 {
    return NativeObjectShapeIdInEnv(&self.env, val)
}

/// O(1) zero-allocation check returning `true` when `val` is a JS object that has (or may dynamically expose)
/// indexed elements: excludes `ArrayBuffer`/`SharedArrayBuffer` (whose `OffElements` holds raw
/// backing storage) and returns `true` for `Proxy`, `WindowProxy`, `StringWrapper`, `MappedArguments`,
/// `SharedArray`, and integer-indexed `TypedArray` exotic objects.
export Inside.ObjectHasElements(&self, val: word.Value): bool {
    if !word.IsObject(val) {
        return false
    }
    oh := self.env.s.bt.ReadCell(self.env.s.c, word.RefIndex(val), cage.ObjectHeaderBytes) else {
        return false
    }
    sid := oh.U32(cage.OffShapeId)
    rec := self.env.ss.GetShape(sid)
    if !rec.IsValid() {
        return false
    }
    if rec.instance_type == cell.InstanceArrayBuffer || rec.instance_type == cell.InstanceSharedArrayBuffer {
        return false
    }
    if rec.instance_type == cell.InstanceProxy ||
        rec.instance_type == cell.InstanceWindowProxy ||
        rec.instance_type == cell.InstanceStringWrapper ||
        rec.instance_type == cell.InstanceMappedArguments ||
        rec.instance_type == exotic.InstanceSharedArray ||
        (rec.flags & shape.ShapeFlagIntegerIndexed) != 0 {
        return true
    }
    return oh.U32(cage.OffElements) != 0
}

/// Inspects `shape_id`'s own-property storage layout and populates `out_fields` (clearing it first) with all public
/// own property descriptors in declaration order.
/// Returns `none` if `shape_id` is invalid; for dictionary shapes, returns `ObjectShapeLayout(is_dictionary: true)`
/// with empty `out_fields`.
export Inside.InspectObjectShapeLayout(
    &self,
    shape_id: u32,
    out_fields: mut List[ShapedFieldDesc],
): OutOfMemory!?ObjectShapeLayout {
    out_fields.Clear()
    r := self.env.ss.Table().RefExact(shape_id) else {
        return none
    }
    rec := r.Record()
    if !rec.IsValid() {
        return none
    }
    is_dict := (rec.flags & shape.ShapeFlagDictionary) != 0
    is_exotic := (rec.flags & shape.ShapeFlagExoticGet) != 0
    var has_acc := false
    if !is_dict {
        cl := self.env.s.Cells()
        n := u32(rec.prop_count)
        var i: u32 = 0
        for i < n {
            d := rec.descriptors.At(i)
            raw_attrs := shape.DescriptorAttrs(d)
            if (raw_attrs & shape.AttrPrivate) != 0 {
                i = i +% 1
                continue
            }
            key := shape.DescriptorKey(d)
            attrs := shape.EffectiveAttrs(rec.flags, raw_attrs)
            acc := (attrs & shape.AttrAccessor) != 0
            if acc {
                has_acc = true
            }
            try out_fields.Push(ShapedFieldDesc(
                key_atom: key,
                slot: Trunc[u16](shape.DescriptorSlot(d)),
                attrs: attrs,
                is_accessor: acc,
                is_enumerable: (attrs & shape.AttrEnumerable) != 0,
                is_symbol: symbol.IsSymbol(cl, key),
            ))
            i = i +% 1
        }
    }
    obj_proto := self.env.realm.GetIntrinsic(realm.IntrinsicId.ObjectProto)
    var is_null_proto := false
    var is_default_object_proto := false
    if rec.instance_type != cell.InstanceProxy && rec.instance_type != cell.InstanceWindowProxy {
        if proto := self.env.realm.ResolveShapePrototypeOwned(&rec) {
            if proto == word.Null {
                is_null_proto = true
            } else if word.IsObject(obj_proto) && proto == obj_proto {
                is_default_object_proto = true
            }
        }
    }
    is_plain := rec.instance_type == cell.InstanceOrdinary &&
        rec.internal_words == 0 &&
        !is_dict &&
        !is_exotic &&
        !has_acc &&
        (rec.flags & (shape.ShapeFlagIntegerIndexed | shape.ShapeFlagCallable | shape.ShapeFlagNoTransitions)) == 0
    return some(ObjectShapeLayout(
        shape_id: shape_id,
        instance_type: rec.instance_type,
        inline_cap: rec.inline_cap,
        internal_words: rec.internal_words,
        prop_count: rec.prop_count,
        is_dictionary: is_dict,
        is_exotic_get: is_exotic,
        is_ordinary_plain: is_plain,
        has_accessors: has_acc,
        is_default_object_proto: is_default_object_proto,
        is_null_proto: is_null_proto,
    ))
}

/// O(1) zero-allocation direct slot read for shape-cached projection.
/// Verifies `val` is an object whose current `shape_id == expected_shape_id`, the shape is non-dictionary and
/// non-exotic-get, and `slot_index` names a direct non-accessor, non-private data property (inline OR overflow).
/// Returns `none` on shape mismatch, dictionary/exotic shape, accessor slot, or out-of-range slot.
export Inside.ReadObjectSlotDirect(&self, val: word.Value, expected_shape_id: u32, slot_index: u16): ?word.Value {
    return NativeReadObjectSlotDirectInEnv(&self.env, val, expected_shape_id, slot_index)
}

/// Fast zero-allocation own data property read by pre-interned `atom_id` on any non-dictionary, non-exotic-get,
/// non-shared object (supports both inline and overflow slots).
/// Returns `none` if `val` is not an object, property is absent, property is an accessor/private/array-index, or the
/// object uses dictionary/exotic/shared-struct storage (caller may fall back to `ReadObjectOwnPropertyByName`).
export Inside.ReadObjectOwnDataPropertyFast(&self, val: word.Value, atom_id: u32): ?word.Value {
    if !word.IsObject(val) || atom_id == 0 {
        return none
    }
    cl := self.env.s.Cells()
    if (cl.Flags(atom_id) & string.FlagArrayIndex) != 0 {
        return none
    }
    obj_idx := word.RefIndex(val)
    sid := self.env.s.bt.CellLoadShapeId(self.env.s.c, obj_idx, cage.ObjectHeaderBytes)
    rec := self.env.ss.GetShape(sid)
    if !rec.IsValid() || rec.instance_type == cell.InstanceSharedStruct || (rec.flags & BadFastReadShapeFlags) != 0 {
        return none
    }
    desc := self.env.ss.LookupPropertyIn(sid, &rec, atom_id, cl.HashField(atom_id)) else {
        return none
    }
    if (desc.attrs & (shape.AttrAccessor | shape.AttrPrivate)) != 0 {
        return none
    }
    return ReadObjDataSlot(&self.env, obj_idx, &rec, desc.slot)
}

/// Spec-compliant own-property read by UTF-8 `name` on JS object `val`.
/// Takes the zero-allocation shape fast path for ordinary non-dictionary own data properties (inline & overflow),
/// and falls back to full `[[GetOwnProperty]]` (handling dictionary objects, array-index elements, Proxies, and
/// invoking own getters with `this = val`). Returns `none` if `val` is not an object or has no own property `name`.
export Inside.ReadObjectOwnPropertyByName(mut self, val: word.Value, name: str): EvalError!?word.Value {
    if !word.IsObject(val) {
        return none
    }
    // Zero-allocation fast path when `name` is already interned and non-array-index on a non-dict, non-exotic object.
    nb := name.AsBytes()
    info := string.InfoOfBytes(nb, self.env.s.secret)
    if !info.index {
        obj_idx := word.RefIndex(val)
        sid := self.env.s.bt.CellLoadShapeId(self.env.s.c, obj_idx, cage.ObjectHeaderBytes)
        rec := self.env.ss.GetShape(sid)
        if rec.IsValid() && rec.instance_type == cell.InstanceOrdinary && (rec.flags & (shape.ShapeFlagDictionary | shape.ShapeFlagExoticGet | shape.ShapeFlagIntegerIndexed)) == 0 {
            cl := self.env.s.Cells()
            p := string.BytesProbe(nb)
            if atom := self.env.atoms.Find(cl, &p, info.Key(self.env.s.secret)) {
                if desc := self.env.ss.LookupPropertyIn(sid, &rec, atom, cl.HashField(atom)) {
                    if (desc.attrs & (shape.AttrAccessor | shape.AttrPrivate)) == 0 {
                        return ReadObjDataSlot(&self.env, obj_idx, &rec, desc.slot)
                    }
                } else {
                    return none
                }
            } else {
                // Non-indexed property name has never been interned -> cannot exist as an own property on a shape object.
                return none
            }
        }
    }
    // General fallback: getters, Proxies, dictionary objects, or canonical array-index property names.
    t := runtime.ReserveTopWith(mut self.env, &[val]) else {
        fail OutOfMemory
    }
    defer runtime.Release(mut self.env, t)
    atom := self.env.s.InternBytes(self.env.atoms, nb) else err {
        match err {
            OutOfMemory { fail OutOfMemory }
            _ { return none }
        }
    }
    pk := prop.AtomPropertyKey(self.env.s.Cells(), atom)
    st := runtime.GetOwnPropertyStatus(mut self.env, word.RefIndex(t.Load(&*self.env.vs, 0)), pk)
    if st.outcome == runtime.ProxyOwnOutcome.Exc {
        fail runtime.ScriptThrow(phase: Phase.Runtime)
    }
    if st.outcome == runtime.ProxyOwnOutcome.Term {
        self.env.s.agent_cx.pending = word.Undefined
        fail runtime.ScriptTerminated
    }
    if st.outcome == runtime.ProxyOwnOutcome.Absent {
        return none
    }
    if (st.desc.present & runtime.DescValue) != 0 {
        return some(st.desc.value)
    }
    if (st.desc.present & runtime.DescGet) != 0 {
        if !word.IsObject(st.desc.get) {
            return some(word.Undefined)
        }
        got := runtime.Call(mut self.env, st.desc.get, t.Load(&*self.env.vs, 0), &EmptyCallArgs)
        return some(try CheckCapiSentinel(mut self.env, got))
    }
    return some(word.Undefined)
}
