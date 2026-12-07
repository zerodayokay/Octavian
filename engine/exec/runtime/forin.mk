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

// for-in (ECMA-262 14.7.5.6 ForIn/OfHeadEvaluation, 14.7.5.9 EnumerateObjectProperties, 14.7.5.10
// CreateForInIterator): `ForInPrepare st, o` collects the enumerable String keys of `o` and its prototype chain once,
// into an engine-internal Array the register `st` holds (never visible to script): element 0 the object, element 1
// the next position (the object being walked while the keys are collected), element 2 the verified fast receiver
// `shape_id` (0 for slow-path objects), then the keys. Fast non-dictionary element-free ordinary objects with clean
// prototypes reuse the agent-local shape-keyed `ForInEnumCache` and allocate a single packed `KindPackedAny`
// state Array (or return `undefined` with zero allocations when empty). `ForInNext d, st, done` yields the next key
// still present (skipping `GenericHasKeyed` when `obj`'s `shape_id` still equals `StateShape`), or jumps to `done`.
// Every value word lives in a register or in the state while a call that may allocate runs (CS38).

/// The state Array's slots: the object, the next key's position, the cached fast shape id (0 = slow), then the keys.
const StateObject: i32 = 0
const StatePos: i32 = 1
const StateShape: i32 = 2
const StateKeys: i32 = 3

/// True when fast shape `rec` has zero own enumerable properties (ignoring private names).
ForInShapeHasNoEnumerable(rec: &trusted.ShapeRecord): bool {
    if rec.prop_count == 0 {
        return true
    }
    if rec.descriptors.IsNone() {
        return false
    }
    var i: u32 = 0
    for i < u32(rec.prop_count) {
        d := rec.descriptors.At(i)
        attrs := shape.EffectiveAttrs(rec.flags, shape.DescriptorAttrs(d))
        if (attrs & shape.AttrPrivate) == 0 && (attrs & shape.AttrEnumerable) != 0 {
            return false
        }
        i = i +% 1
    }
    return true
}

/// Verifies on every cache hit that the prototype chain recorded in `ent` still has its exact expected shape(s)
/// AND zero indexed elements (`OffElements == 0`; catches `Object.prototype[0] = ...` which does not bump `ProtoVersion`).
ForInProtoEntryClean(env: &Env, ent: &ForInCacheEntry): bool {
    if ent.proto_kind == ForInProtoNull {
        return true
    }
    cells := env.s.Cells()
    if ent.proto_kind == ForInProtoIntrinsic {
        if u32(ent.proto_intr) >= realm.IntrinsicCount {
            return false
        }
        pv := env.realm.GetIntrinsic(Cast[realm.IntrinsicId](Trunc[u8](ent.proto_intr)))
        if !word.IsObject(pv) {
            return false
        }
        pidx := word.RefIndex(pv)
        if !HasValidRayHeader(cells.bt, pidx) {
            return false
        }
        return cells.bt.CellLoadShapeId(cells.c, pidx, cage.ObjectHeaderBytes) == ent.proto_shape_id &&
            cells.bt.CellLoadRef32(cells.c, pidx, cage.ObjectHeaderBytes, cage.OffElements) == 0
    }
    if ent.proto_kind == ForInProtoObject {
        pidx := ent.proto_idx
        if !HasValidRayHeader(cells.bt, pidx) {
            return false
        }
        if cells.bt.CellLoadShapeId(cells.c, pidx, cage.ObjectHeaderBytes) != ent.proto_shape_id ||
            cells.bt.CellLoadRef32(cells.c, pidx, cage.ObjectHeaderBytes, cage.OffElements) != 0 {
            return false
        }
        if ent.grand_proto_sid == 0 {
            return true
        }
        op := env.realm.GetIntrinsic(realm.IntrinsicId.ObjectProto)
        if !word.IsObject(op) {
            return false
        }
        op_idx := word.RefIndex(op)
        if !HasValidRayHeader(cells.bt, op_idx) {
            return false
        }
        return cells.bt.CellLoadShapeId(cells.c, op_idx, cage.ObjectHeaderBytes) == ent.grand_proto_sid &&
            cells.bt.CellLoadRef32(cells.c, op_idx, cage.ObjectHeaderBytes, cage.OffElements) == 0
    }
    return false
}

/// Validates that prototype shape `rec` is an element-free ordinary/non-exotic fast prototype with zero enumerable keys.
ForInInspectCleanIntrinsicProto(env: &Env, intr: realm.IntrinsicId): ?u32 {
    pv := env.realm.GetIntrinsic(intr)
    if !word.IsObject(pv) {
        return none
    }
    cells := env.s.Cells()
    pidx := word.RefIndex(pv)
    if !HasValidRayHeader(cells.bt, pidx) {
        return none
    }
    if cells.bt.CellLoadRef32(cells.c, pidx, cage.ObjectHeaderBytes, cage.OffElements) != 0 {
        return none
    }
    psid := cells.bt.CellLoadShapeId(cells.c, pidx, cage.ObjectHeaderBytes)
    prec := env.ss.GetShape(psid)
    if !prec.IsValid() || prec.prototype != realm.ProtoNull || prec.realm_subspace != env.realm.Subspace() ||
        (prec.flags & (shape.ShapeFlagDictionary | shape.ShapeFlagExoticGet | shape.ShapeFlagUnstable)) != 0 ||
        !ForInShapeHasNoEnumerable(&prec) {
        return none
    }
    return some(psid)
}

/// Allocates a single packed `KindPackedAny` state Array `[obj, StateKeys, sid, k_0, ..., k_{key_count-1}]` .
/// Caller guarantees `Reg(x, 0) != Reg(x, 1)` so `In(&*env, fp, x, 1)` remains GC-rooted across both allocations.
BuildFastForInState(env: mut Env, fp: u64, x: &Exited, sid: u32, atoms_base: u32, key_count: u16): word.Value {
    var arr_sid := env.jobs.json_parse_cache.forin_cache.arr_root
    if arr_sid == 0 {
        arr_sid = env.ss.GetOrCreateRootShape(none, ArrayRootKey(&*env)) else err {
            return Fault(env, err)
        }
        env.jobs.json_parse_cache.forin_cache.arr_root = arr_sid
    }
    arr_rec := env.ss.GetShape(arr_sid)
    var h := HeapOf(mut *env.s)
    arr := exotic.ArrayCreate(mut h, arr_sid, &arr_rec, 0) else err {
        return Fault(env, err)
    }
    d := Reg(x, 0)
    env.vs.WriteReg(fp, d, word.EncodeObjectUnchecked(arr))
    total := u32(StateKeys) +% u32(key_count)
    var h2 := HeapOf(mut *env.s)
    sv := elements.NewLatticeStore(mut h2, elements.KindPackedAny, total, total, 0) else err {
        return Fault(env, err)
    }
    obj_now := env.vs.ReadReg(fp, Reg(x, 1))
    if !elements.WriteSlot(mut h2, &sv, u32(StateObject), obj_now, true) ||
        !elements.WriteSlot(mut h2, &sv, u32(StatePos), word.BoxInt32(StateKeys), true) ||
        !elements.WriteSlot(mut h2, &sv, u32(StateShape), word.BoxInt32(Trunc[i32](sid)), true) {
        return InternalIn(env)
    }
    atoms := env.jobs.json_parse_cache.forin_cache.atoms.Items()
    base := Cast[int](atoms_base)
    cnt := Cast[int](key_count)
    for i in 0..cnt {
        kw := word.EncodeStringUnchecked(atoms[base + i])
        if !elements.WriteSlot(mut h2, &sv, u32(StateKeys) +% Trunc[u32](Cast[u64](i)), kw, true) {
            return InternalIn(env)
        }
    }
    st_idx := word.RefIndex(env.vs.ReadReg(fp, d))
    if !elements.InstallStore(mut h2, st_idx, &sv) || !elements.SetArrayLengthField(mut h2, st_idx, total) {
        return InternalIn(env)
    }
    return env.vs.ReadReg(fp, d)
}

/// Attempts the shape-keyed `ForInEnumCache` fast path for ordinary element-free objects with clean prototypes .
/// Returns `some(state_or_undefined_or_sentinel)` when handled, or `none` to fall back to full `CollectKeys`.
ForInTryFastPrepare(env: mut Env, fp: u64, x: &Exited): ?word.Value {
    if Reg(x, 0) == Reg(x, 1) {
        return none
    }
    obj_w := In(&*env, fp, x, 1)
    if !word.IsObject(obj_w) {
        return none
    }
    if !env.jobs.json_parse_cache.forin_cache.Prepare(
        env.realm.Id(),
        env.realm.Subspace(),
        env.cycle.PublicShapeEpoch(),
        env.realm.ProtoVersion(),
    ) {
        return none
    }
    cells := env.s.Cells()
    obj := word.RefIndex(obj_w)
    if cells.bt.CellLoadRef32(cells.c, obj, cage.ObjectHeaderBytes, cage.OffElements) != 0 {
        return none
    }
    sid := cells.bt.CellLoadShapeId(cells.c, obj, cage.ObjectHeaderBytes)
    if sid == 0 {
        return none
    }
    slot := int((sid ^ (sid >> 6)) & ForInCacheMask)
    ent := env.jobs.json_parse_cache.forin_cache.entries.Items()[slot]
    if ent.shape_id == sid && ForInProtoEntryClean(&*env, &ent) {
        env.jobs.json_parse_cache.forin_cache.hits = env.jobs.json_parse_cache.forin_cache.hits +% 1
        if ent.key_count == 0 {
            return some(word.Undefined)
        }
        return some(BuildFastForInState(env, fp, x, sid, ent.atoms_base, ent.key_count))
    }
    // Cache miss: verify shape & prototype eligibility and populate cache entry.
    rec := env.ss.GetShape(sid)
    if !rec.IsValid() || rec.instance_type != cell.InstanceOrdinary || rec.realm_subspace != env.realm.Subspace() ||
        (rec.flags & (shape.ShapeFlagDictionary | shape.ShapeFlagExoticGet | shape.ShapeFlagUnstable)) != 0 ||
        rec.prop_count > u16(ForInMaxCachedKeys) || (rec.prop_count > 0 && rec.descriptors.IsNone()) {
        return none
    }
    var proto_kind: u8 = ForInProtoNull
    var proto_intr: u16 = 0
    var proto_idx: u32 = 0
    var proto_sid: u32 = 0
    var grand_sid: u32 = 0
    if rec.prototype == realm.ProtoNull {
        proto_kind = ForInProtoNull
    } else if intr := realm.DecodeIntrinsicProto(rec.prototype) {
        ps := ForInInspectCleanIntrinsicProto(&*env, intr) else {
            return none
        }
        proto_kind = ForInProtoIntrinsic
        proto_intr = Trunc[u16](realm.IntrinsicIndex(intr))
        proto_sid = ps
    } else if realm.IsObjectProto(rec.prototype) {
        pidx := word.RefIndex(rec.prototype)
        if !HasValidRayHeader(cells.bt, pidx) {
            return none
        }
        if cells.bt.CellLoadRef32(cells.c, pidx, cage.ObjectHeaderBytes, cage.OffElements) != 0 {
            return none
        }
        ps := cells.bt.CellLoadShapeId(cells.c, pidx, cage.ObjectHeaderBytes)
        prec := env.ss.GetShape(ps)
        if !prec.IsValid() || prec.instance_type != cell.InstanceOrdinary || prec.realm_subspace != env.realm.Subspace() ||
            (prec.flags & (shape.ShapeFlagDictionary | shape.ShapeFlagExoticGet | shape.ShapeFlagUnstable)) != 0 ||
            !ForInShapeHasNoEnumerable(&prec) {
            return none
        }
        if prec.prototype == realm.ProtoNull {
            grand_sid = 0
        } else if g_intr := realm.DecodeIntrinsicProto(prec.prototype) {
            if g_intr != realm.IntrinsicId.ObjectProto {
                return none
            }
            gs := ForInInspectCleanIntrinsicProto(&*env, g_intr) else {
                return none
            }
            grand_sid = gs
        } else {
            return none
        }
        proto_kind = ForInProtoObject
        proto_idx = pidx
        proto_sid = ps
    } else {
        return none
    }
    var keys_buf: [ForInMaxCachedKeys]u32 = [0; ForInMaxCachedKeys]
    var k_cnt: int = 0
    var di: u32 = 0
    for di < u32(rec.prop_count) {
        d := rec.descriptors.At(di)
        attrs := shape.EffectiveAttrs(rec.flags, shape.DescriptorAttrs(d))
        if (attrs & shape.AttrPrivate) == 0 && (attrs & shape.AttrEnumerable) != 0 {
            k := shape.DescriptorKey(d)
            if !symbol.IsSymbol(cells, k) {
                if (cells.Gc(k) & cage.GcPublic) == 0 || (cells.Flags(k) & string.FlagArrayIndex) != 0 {
                    return none
                }
                keys_buf[k_cnt] = k
                k_cnt += 1
            }
        }
        di = di +% 1
    }
    if env.jobs.json_parse_cache.forin_cache.atoms.Len() + k_cnt > ForInMaxAtomPool {
        env.jobs.json_parse_cache.forin_cache.Clear()
    }
    atoms_base := Trunc[u32](Cast[u64](env.jobs.json_parse_cache.forin_cache.atoms.Len()))
    for i in 0..k_cnt {
        env.jobs.json_parse_cache.forin_cache.atoms.Push(keys_buf[i]) else {
            env.jobs.json_parse_cache.forin_cache.atoms.Truncate(Cast[int](atoms_base))
            return none
        }
    }
    env.jobs.json_parse_cache.forin_cache.entries.ItemsMut()[slot] = ForInCacheEntry(
        shape_id: sid,
        proto_kind: proto_kind,
        proto_intr: proto_intr,
        proto_idx: proto_idx,
        proto_shape_id: proto_sid,
        grand_proto_sid: grand_sid,
        atoms_base: atoms_base,
        key_count: Trunc[u16](Cast[u64](k_cnt)),
    )
    env.jobs.json_parse_cache.forin_cache.fills = env.jobs.json_parse_cache.forin_cache.fills +% 1
    if k_cnt == 0 {
        return some(word.Undefined)
    }
    return some(BuildFastForInState(env, fp, x, sid, atoms_base, Trunc[u16](Cast[u64](k_cnt))))
}

// ECMA-262 14.7.5.6 ForIn/OfHeadEvaluation (sec-runtime-semantics-forinofheadevaluation), steps 6 and 7
/// `ForInPrepare st, o` at `fp`: the iteration state of `o` (written to `st` as it is built), or undefined (nothing
/// to visit) for undefined and null, or a sentinel.
ForInPrepareAt(env: mut Env, fp: u64, x: &Exited): word.Value {
    // 6.a. If exprValue is either undefined or null, return Completion { [[Type]]: break }.
    if word.IsUndefinedOrNull(In(&*env, fp, x, 1)) {
        return word.Undefined
    }
    if fast := ForInTryFastPrepare(env, fp, x) {
        return fast
    }
    // 6.b. Let obj be ! ToObject(exprValue).
    obj := ToObject(env, In(&*env, fp, x, 1))
    if word.IsSentinel(obj) {
        return obj
    }
    d := Reg(x, 0)
    env.vs.WriteReg(fp, d, obj)
    // 6.c. Let iterator be EnumerateObjectProperties(obj): the state, its object, cursor `obj`, and shape 0 (slow).
    st := NewArrayIn(env)
    if word.IsSentinel(st) {
        return st
    }
    held := env.vs.ReadReg(fp, d)
    env.vs.WriteReg(fp, d, st)
    r0 := GenericDefineKeyed(env, env.vs.ReadReg(fp, d), word.BoxInt32(StateObject), held)
    if word.IsSentinel(r0) {
        return r0
    }
    r1 := GenericDefineKeyed(env, env.vs.ReadReg(fp, d), word.BoxInt32(StatePos), GenericGetKeyed(env, env.vs.ReadReg(fp, d), word.BoxInt32(StateObject)))
    if word.IsSentinel(r1) {
        return r1
    }
    r2 := GenericDefineKeyed(env, env.vs.ReadReg(fp, d), word.BoxInt32(StateShape), word.BoxInt32(0))
    if word.IsSentinel(r2) {
        return r2
    }
    // DEFECT MKH-404: a fresh sub-arena per call stands in for a mark and release of the agent's scratch arena.
    var sc := env.scratch.Sub() else {
        return InternalIn(env)
    }
    defer sc.Free()
    r := CollectKeys(env, &sc, fp, d)
    if word.IsSentinel(r) {
        return r
    }
    return env.vs.ReadReg(fp, d)
}

// ECMA-262 14.7.5.9 EnumerateObjectProperties (sec-enumerate-object-properties)
/// Appends to the state in register `d` every enumerable String key of its object and of its prototypes, each once,
/// own keys first and each object's in [[OwnPropertyKeys]] order; a key an earlier object has (enumerable or not)
/// shadows later ones. Leaves the position at the first key. Undefined, or a sentinel.
CollectKeys(env: mut Env, a: &Arena, fp: u64, d: u32): word.Value {
    // Keys already seen: indexes by number, names by atom (named keys are atoms, PR1), so no check allocates.
    var seen_indexes := List[u64].New(a)
    var seen_names := List[word.Value].New(a)
    var next: i32 = StateKeys
    var depth := 0
    for {
        cur := GenericGetKeyed(env, env.vs.ReadReg(fp, d), word.BoxInt32(StatePos))
        if !word.IsObject(cur) {
            break
        }
        var indexes := List[u32].New(a)
        var names := List[word.Value].New(a)
        st := OwnPropertyKeysStatus(env, word.RefIndex(cur), mut indexes, mut names)
        if word.IsSentinel(st) {
            return st
        }
        for i in indexes.Items() {
            if depth > 0 && Contains(seen_indexes.Items(), u64(i)) {
                continue
            }
            seen_indexes.Push(u64(i)) else {
                return InternalIn(env)
            }
            on := Enumerable(env, fp, d, prop.PropertyKey.Index(i: i))
            if word.IsSentinel(on) {
                return on
            }
            if on == word.True {
                s := ToString(env, word.Box(Cast[f64](i)))
                if word.IsSentinel(s) {
                    return s
                }
                r := GenericDefineKeyed(env, env.vs.ReadReg(fp, d), word.BoxInt32(next), s)
                if word.IsSentinel(r) {
                    return r
                }
                next += 1
            }
        }
        for j in 0..names.Len() {
            // A Symbol is never enumerated (14.7.5.9).
            if !word.IsString(names.Items()[j]) || (depth > 0 && Contains(seen_names.Items(), names.Items()[j])) {
                continue
            }
            seen_names.Push(names.Items()[j]) else {
                return InternalIn(env)
            }
            on := Enumerable(env, fp, d, prop.AtomPropertyKey(env.s.Cells(), word.RefIndex(names.Items()[j])))
            if word.IsSentinel(on) {
                return on
            }
            if on == word.True {
                r := GenericDefineKeyed(env, env.vs.ReadReg(fp, d), word.BoxInt32(next), names.Items()[j])
                if word.IsSentinel(r) {
                    return r
                }
                next += 1
            }
        }
        proto := GetPrototypeOf(env, word.RefIndex(GenericGetKeyed(env, env.vs.ReadReg(fp, d), word.BoxInt32(StatePos))))
        if word.IsSentinel(proto) {
            return proto
        }
        r := GenericSetKeyed(env, env.vs.ReadReg(fp, d), word.BoxInt32(StatePos), proto, true)
        if word.IsSentinel(r) {
            return r
        }
        depth += 1
    }
    return GenericSetKeyed(env, env.vs.ReadReg(fp, d), word.BoxInt32(StatePos), word.BoxInt32(StateKeys), true)
}

/// Whether the object being walked (the state's cursor, in register `d`) has own property `key` and it is enumerable:
/// True or False, or a sentinel.
Enumerable(env: mut Env, fp: u64, d: u32, key: prop.PropertyKey): word.Value {
    cur := GenericGetKeyed(env, env.vs.ReadReg(fp, d), word.BoxInt32(StatePos))
    if !word.IsObject(cur) {
        return InternalIn(env)
    }
    res := GetOwnPropertyStatus(env, word.RefIndex(cur), key)
    if res.outcome == ProxyOwnOutcome.Term {
        return word.Term
    }
    if res.outcome == ProxyOwnOutcome.Exc {
        return word.Exc
    }
    if res.outcome == ProxyOwnOutcome.Absent {
        return word.False
    }
    return word.BoxBool((res.desc.attrs & shape.AttrEnumerable) != 0)
}

/// True when `v` is one of `items` (an index, or a name's word).
Contains(items: []u64, v: u64): bool {
    for it in items {
        if it == v {
            return true
        }
    }
    return false
}

/// Fast `KindPackedAny` state Array step for `ForInNextAt` : returns `some(resume)` when the loop terminates
/// (`i >= sv.len`) or yields the next key via O(1) unchanged-shape check, or `none` to fall back to `GenericHasKeyed`.
ForInTryFastNext(env: mut Env, fp: u64, x: &Exited, st_w: word.Value, done: Resume): ?Resume {
    var h := HeapOf(mut *env.s)
    sv := elements.ReadStore(&h, word.RefIndex(st_w))
    if sv.idx == 0 || sv.kind != elements.KindPackedAny || sv.len < u32(StateKeys) {
        return none
    }
    pos_w := elements.ReadSlot(&h, &sv, u32(StatePos)) else {
        return none
    }
    if !word.IsInt32(pos_w) {
        return none
    }
    i := word.UnboxInt32(pos_w)
    n := Cast[i32](sv.len)
    if i >= n {
        return some(done)
    }
    if i < StateKeys {
        return none
    }
    sh_w := elements.ReadSlot(&h, &sv, u32(StateShape)) else {
        return none
    }
    if !word.IsInt32(sh_w) {
        return none
    }
    cached_sid := Trunc[u32](word.UnboxInt32(sh_w))
    if cached_sid == 0 {
        return none
    }
    obj_w := elements.ReadSlot(&h, &sv, u32(StateObject)) else {
        return none
    }
    if !word.IsObject(obj_w) || h.ShapeId(word.RefIndex(obj_w)) != cached_sid {
        return none
    }
    k := elements.ReadSlot(&h, &sv, Trunc[u32](i)) else {
        return none
    }
    env.vs.WriteReg(fp, Reg(x, 0), k)
    if !elements.WriteSlot(mut h, &sv, u32(StatePos), word.BoxInt32(i + 1), false) {
        return none
    }
    return some(Resume(fp: fp, pc: x.next, raise: word.Undefined))
}

// ECMA-262 14.7.5.10.2.1 %ForInIteratorPrototype%.next (sec-%foriniteratorprototype%.next)
/// `ForInNext d, st, done` at `fp`: writes the next key of state `st` still present on the object (a key deleted
/// before its visit is skipped) to `d` and goes on after the instruction, or goes to `done` when none is left.
ForInNextAt(env: mut Env, fp: u64, x: &Exited): Resume {
    done := Resume(fp: fp, pc: x.ins.pc +% Trunc[u32](x.ins.operands[2].val), raise: word.Undefined)
    st_w := In(&*env, fp, x, 1)
    if !word.IsObject(st_w) {
        return done
    }
    if fast := ForInTryFastNext(env, fp, x, st_w, done) {
        return fast
    }
    pos := GenericGetKeyed(env, In(&*env, fp, x, 1), word.BoxInt32(StatePos))
    if !word.IsInt32(pos) {
        return Resume(fp: fp, pc: x.ins.pc, raise: InternalIn(env))
    }
    var i := word.UnboxInt32(pos)
    len := GenericGetNamed(env, In(&*env, fp, x, 1), env.names.length)
    if !word.IsInt32(len) {
        return Resume(fp: fp, pc: x.ins.pc, raise: InternalIn(env))
    }
    n := word.UnboxInt32(len)
    for i < n {
        k := GenericGetKeyed(env, In(&*env, fp, x, 1), word.BoxInt32(i))
        if word.IsSentinel(k) {
            return Resume(fp: fp, pc: x.ins.pc, raise: k)
        }
        // The key waits in `d` while the object is asked for it.
        env.vs.WriteReg(fp, Reg(x, 0), k)
        i += 1
        has := GenericHasKeyed(env, GenericGetKeyed(env, In(&*env, fp, x, 1), word.BoxInt32(StateObject)), In(&*env, fp, x, 0))
        if word.IsSentinel(has) {
            return Resume(fp: fp, pc: x.ins.pc, raise: has)
        }
        if has == word.True {
            r := GenericSetKeyed(env, In(&*env, fp, x, 1), word.BoxInt32(StatePos), word.BoxInt32(i), true)
            if word.IsSentinel(r) {
                return Resume(fp: fp, pc: x.ins.pc, raise: r)
            }
            return Resume(fp: fp, pc: x.next, raise: word.Undefined)
        }
    }
    return done
}
