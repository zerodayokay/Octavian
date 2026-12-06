// Why: Verifies `SharedStruct` and `SharedArray` publication, concurrent tear freedom, and public-GC heap integrity across multiple tasks.
// What: `TearMask`, `TearWriters`, `TearReaders`, `TearIters`, `TestUnbounded`, and three `test` blocks covering shared publication/Atomics, 8x8 tear resistance, and `PublicGC` stress.
// How: Spawns concurrent writer and reader tasks over shared objects and exercises nursery string, BigInt, and symbol publication across `PublicGC` cycles.

import oct_base.sync
import oct_heap.cage
import oct_heap.cx
import oct_heap.halo
import oct_heap.stack
import oct_heap.trusted
import oct_heap.verify
import oct_heap.walk
import oct_heap.word
import oct_object.bigint
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.exotic
import oct_object.prop
import oct_object.realm
import oct_object.shape
import oct_object.string
import oct_object.symbol
import oct_object.value
import oct_platform.vm
import runtime
import std.atomic

NewAtom(env: mut runtime.Env, s: str, ck: mut string.Checks): u32 {
    return env.s.InternBytes(env.atoms, s.AsBytes()) else err {
        _ = err
        ck.That(false)
        return 0
    }
}

BodySharedStructA13AndAtomics(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks): void {
    _ = a
    _ = sys
    temps_init: [8]word.Value = [word.Undefined; 8]
    t := runtime.ReserveTopWith(env, temps_init[..]) else {
        ck.That(false)
        return
    }
    defer runtime.Release(env, t)

    // Create a cluster-interned SharedStruct shape with 5 fields: f0, f1, str, bi, sym.
    f0 := NewAtom(env, "f0", ck)
    f1 := NewAtom(env, "f1", ck)
    f2 := NewAtom(env, "str", ck)
    f3 := NewAtom(env, "bi", ck)
    f4 := NewAtom(env, "sym", ck)
    field_atoms: [5]u32 = [f0, f1, f2, f3, f4]
    ss_sid := env.ss.CreateSharedStructShape(0xAA01, word.Null, field_atoms[..], shape.AttrWritable | shape.AttrEnumerable) else {
        ck.That(false)
        return
    }
    ss_rec := env.ss.GetShape(ss_sid)
    ss_idx := exotic.SharedStructCreate(mut *env.s.public, env.s.c, env.s.tbl, env.s.pool, mut *env.s.bt, mut *env.s.chunks, &*env.s.agent_cx, ss_sid, &ss_rec) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 0, word.EncodeObjectUnchecked(ss_idx))

    // Also create a nested SharedStruct, a SharedArray(4), a Mutex, and a Condition (all shareable targets).
    sa_sid := env.ss.GetOrCreateSharedArrayShape(word.Null) else {
        ck.That(false)
        return
    }
    sa_rec := env.ss.GetShape(sa_sid)
    sa_idx := exotic.SharedArrayCreate(mut *env.s.public, env.s.c, env.s.tbl, env.s.pool, mut *env.s.bt, mut *env.s.chunks, &*env.s.agent_cx, sa_sid, &sa_rec, 4) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 1, word.EncodeObjectUnchecked(sa_idx))

    mtx_sid := env.ss.GetOrCreateMutexShape(word.Null) else {
        ck.That(false)
        return
    }
    mtx_rec := env.ss.GetShape(mtx_sid)
    mtx_idx := exotic.MutexCreate(mut *env.s.public, env.s.c, env.s.tbl, env.s.pool, mut *env.s.bt, mut *env.s.chunks, &*env.s.agent_cx, mtx_sid, &mtx_rec) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 2, word.EncodeObjectUnchecked(mtx_idx))

    cond_sid := env.ss.GetOrCreateConditionShape(word.Null) else {
        ck.That(false)
        return
    }
    cond_rec := env.ss.GetShape(cond_sid)
    cond_idx := exotic.ConditionCreate(mut *env.s.public, env.s.c, env.s.tbl, env.s.pool, mut *env.s.bt, mut *env.s.chunks, &*env.s.agent_cx, cond_sid, &cond_rec) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 3, word.EncodeObjectUnchecked(cond_idx))

    // Initial fields & SharedArray elements are undefined.
    k_f0 := prop.AtomPropertyKey(env.s.Cells(), f0)
    k_f1 := prop.AtomPropertyKey(env.s.Cells(), f1)
    k_f4 := prop.AtomPropertyKey(env.s.Cells(), f4)
    ck.That(CallAtomics(env, "load", [t.Load(&*env.vs, 0), word.EncodeStringUnchecked(f0)][..]) == word.Undefined)
    ck.That(CallAtomics(env, "load", [t.Load(&*env.vs, 1), word.BoxInt32(0)][..]) == word.Undefined)

    // 1. Allow primitives: undefined, null, boolean, int32, double, NaN, -0.
    _ = CallAtomics(env, "store", [t.Load(&*env.vs, 0), word.EncodeStringUnchecked(f0), word.Null][..])
    ck.That(CallAtomics(env, "load", [t.Load(&*env.vs, 0), word.EncodeStringUnchecked(f0)][..]) == word.Null)
    _ = CallAtomics(env, "store", [t.Load(&*env.vs, 0), word.EncodeStringUnchecked(f0), word.True][..])
    ck.That(CallAtomics(env, "load", [t.Load(&*env.vs, 0), word.EncodeStringUnchecked(f0)][..]) == word.True)
    _ = CallAtomics(env, "store", [t.Load(&*env.vs, 0), word.EncodeStringUnchecked(f0), word.BoxInt32(-42)][..])
    ck.That(CallAtomics(env, "load", [t.Load(&*env.vs, 0), word.EncodeStringUnchecked(f0)][..]) == word.BoxInt32(-42))
    _ = CallAtomics(env, "store", [t.Load(&*env.vs, 0), word.EncodeStringUnchecked(f0), word.Box(3.5)][..])
    ck.That(CallAtomics(env, "load", [t.Load(&*env.vs, 0), word.EncodeStringUnchecked(f0)][..]) == word.Box(3.5))

    // 2. Publish nursery flat string, UTF-16 rope, slice string, BigInt, and private symbol.
    lhs := env.s.NewFlat("nursery_".AsBytes()) else {
        ck.That(false)
        return
    }
    rhs := env.s.NewFlat("rope_value_0123456789_0123456789".AsBytes()) else {
        ck.That(false)
        return
    }
    rope := env.s.Concat(lhs, rhs) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 4, word.EncodeStringUnchecked(rope))
    ck.That((env.s.bt.CellLoadGc(env.s.c, word.RefIndex(t.Load(&*env.vs, 4)), cage.CellHeaderBytes) & cage.GcPublic) == 0)
    stored_rope := CallAtomics(env, "store", [t.Load(&*env.vs, 0), word.EncodeStringUnchecked(f2), t.Load(&*env.vs, 4)][..])
    ck.That(word.IsString(stored_rope))
    ck.That((env.s.bt.CellLoadGc(env.s.c, word.RefIndex(stored_rope), cage.CellHeaderBytes) & cage.GcPublic) != 0)
    loaded_rope := CallAtomics(env, "load", [t.Load(&*env.vs, 0), word.EncodeStringUnchecked(f2)][..])
    ck.That(loaded_rope == stored_rope)
    ck.That(env.s.Cells().Form(word.RefIndex(loaded_rope)) == string.FormFlat)

    // Nursery BigInt publication via Atomics.store.
    bi := Bi(env, "-98765432101234")
    t.Store(mut *env.vs, 4, bi)
    ck.That((env.s.bt.CellLoadGc(env.s.c, word.RefIndex(bi), cage.CellHeaderBytes) & cage.GcPublic) == 0)
    stored_bi := CallAtomics(env, "store", [t.Load(&*env.vs, 0), word.EncodeStringUnchecked(f3), t.Load(&*env.vs, 4)][..])
    ck.That(word.IsBigInt(stored_bi))
    ck.That((env.s.bt.CellLoadGc(env.s.c, word.RefIndex(stored_bi), cage.CellHeaderBytes) & cage.GcPublic) != 0)

    // Nursery Symbol (with nursery description) publication via SharedWriteByKey.
    sym_desc := env.s.NewFlat("priv_sym".AsBytes()) else {
        ck.That(false)
        return
    }
    hasher := cell.AgentHashGen.New(env.s.state, TestAgent, TestSecret)
    var pinned := halo.PinnedSymbolAllocator.New(a, TestAgent, 0)
    defer pinned.Close()
    sym := symbol.NewSymbol(mut *env.s, mut pinned, &hasher, word.EncodeStringUnchecked(sym_desc)) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 4, word.EncodeSymbolUnchecked(sym))
    ck.That((env.s.bt.CellLoadGc(env.s.c, sym, cage.CellHeaderBytes) & cage.GcPublic) == 0)
    wrote_sym := SharedWriteByKey(env, &t, 0, 4, k_f4, true)
    ck.That(word.IsSymbol(wrote_sym))
    ck.That((env.s.bt.CellLoadGc(env.s.c, word.RefIndex(wrote_sym), cage.CellHeaderBytes) & cage.GcPublic) != 0)

    // 3. Allow SharedStruct, SharedArray, Mutex, Condition via SharedWriteByKey & Atomics.store.
    t.Store(mut *env.vs, 5, t.Load(&*env.vs, 1))
    ck.That(SharedWriteByKey(env, &t, 0, 5, k_f1, true) == t.Load(&*env.vs, 1))
    ck.That(CallAtomics(env, "store", [t.Load(&*env.vs, 1), word.BoxInt32(0), t.Load(&*env.vs, 2)][..]) == t.Load(&*env.vs, 2))
    ck.That(CallAtomics(env, "store", [t.Load(&*env.vs, 1), word.BoxInt32(1), t.Load(&*env.vs, 3)][..]) == t.Load(&*env.vs, 3))
    ck.That(CallAtomics(env, "load", [t.Load(&*env.vs, 1), word.BoxInt32(0)][..]) == t.Load(&*env.vs, 2))
    ck.That(CallAtomics(env, "load", [t.Load(&*env.vs, 1), word.BoxInt32(1)][..]) == t.Load(&*env.vs, 3))

    // 4. Reject ordinary object, array, TypedArray, SharedArrayBuffer BEFORE mutating field/element.
    t.Store(mut *env.vs, 6, word.BoxInt32(123))
    _ = CallAtomics(env, "store", [t.Load(&*env.vs, 0), word.EncodeStringUnchecked(f0), t.Load(&*env.vs, 6)][..])
    _ = CallAtomics(env, "store", [t.Load(&*env.vs, 1), word.BoxInt32(2), word.BoxInt32(456)][..])

    plain_idx := NewPlain(env, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto)) else {
        ck.That(false)
        return
    }
    plain_o := word.EncodeObjectUnchecked(plain_idx)
    sab := NewSab(env, [word.BoxInt32(16)][..])
    ta := NewTa(env, realm.IntrinsicId.Int32Array, [word.BoxInt32(4)][..])
    for bad in [plain_o, sab, ta] {
        t.Store(mut *env.vs, 6, bad)
        ck.That(ThrewType(env, SharedWriteByKey(env, &t, 0, 6, k_f0, false)))
        ck.That(CallAtomics(env, "load", [t.Load(&*env.vs, 0), word.EncodeStringUnchecked(f0)][..]) == word.BoxInt32(123))
        ck.That(ThrewType(env, CallAtomics(env, "store", [t.Load(&*env.vs, 0), word.EncodeStringUnchecked(f0), t.Load(&*env.vs, 6)][..])))
        ck.That(CallAtomics(env, "load", [t.Load(&*env.vs, 0), word.EncodeStringUnchecked(f0)][..]) == word.BoxInt32(123))
        ck.That(ThrewType(env, CallAtomics(env, "exchange", [t.Load(&*env.vs, 1), word.BoxInt32(2), t.Load(&*env.vs, 6)][..])))
        ck.That(CallAtomics(env, "load", [t.Load(&*env.vs, 1), word.BoxInt32(2)][..]) == word.BoxInt32(456))
        ck.That(ThrewType(env, CallAtomics(env, "compareExchange", [t.Load(&*env.vs, 1), word.BoxInt32(2), word.BoxInt32(456), t.Load(&*env.vs, 6)][..])))
        ck.That(CallAtomics(env, "load", [t.Load(&*env.vs, 1), word.BoxInt32(2)][..]) == word.BoxInt32(456))
    }

    // 5. Atomics.exchange & Atomics.compareExchange (value match including distinct equal nursery strings & -0/+0).
    ex_prev := CallAtomics(env, "exchange", [t.Load(&*env.vs, 0), word.EncodeStringUnchecked(f0), word.Box(-0.0)][..])
    ck.That(ex_prev == word.BoxInt32(123))
    // +0.0 is NOT SameValue-equal to -0.0: compareExchange must fail without replacing.
    cas_neg0_miss := CallAtomics(env, "compareExchange", [t.Load(&*env.vs, 0), word.EncodeStringUnchecked(f0), word.BoxInt32(0), word.BoxInt32(999)][..])
    ck.That(value.NumberValue(cas_neg0_miss) == 0.0 && (cas_neg0_miss & (1 << 63)) != 0)
    ck.That(CallAtomics(env, "load", [t.Load(&*env.vs, 0), word.EncodeStringUnchecked(f0)][..]) == word.Box(-0.0))
    // Exact -0.0 expected succeeds.
    cas_neg0_hit := CallAtomics(env, "compareExchange", [t.Load(&*env.vs, 0), word.EncodeStringUnchecked(f0), word.Box(-0.0), word.BoxInt32(77)][..])
    ck.That((cas_neg0_hit & (1 << 63)) != 0)
    ck.That(CallAtomics(env, "load", [t.Load(&*env.vs, 0), word.EncodeStringUnchecked(f0)][..]) == word.BoxInt32(77))

    // Equal-by-value distinct nursery string matches published string in Atomics.compareExchange.
    dup_str := env.s.NewFlat("nursery_rope_value_0123456789_0123456789".AsBytes()) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 6, word.EncodeStringUnchecked(dup_str))
    next_str := env.s.NewFlat("replaced_value".AsBytes()) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 7, word.EncodeStringUnchecked(next_str))
    cas_str := CallAtomics(env, "compareExchange", [t.Load(&*env.vs, 0), word.EncodeStringUnchecked(f2), t.Load(&*env.vs, 6), t.Load(&*env.vs, 7)][..])
    eq_cas := runtime.SameValue(mut *env.s, cas_str, t.Load(&*env.vs, 6)) else { false }
    ck.That(eq_cas)
    loaded_after_cas := CallAtomics(env, "load", [t.Load(&*env.vs, 0), word.EncodeStringUnchecked(f2)][..])
    eq_loaded := runtime.SameValue(mut *env.s, loaded_after_cas, t.Load(&*env.vs, 7)) else { false }
    ck.That(eq_loaded)

    // Missing field, SharedArray.length, and SharedArray OOB reject in Atomics.
    miss_atom := NewAtom(env, "missing", ck)
    ck.That(ThrewType(env, CallAtomics(env, "load", [t.Load(&*env.vs, 0), word.EncodeStringUnchecked(miss_atom)][..])))
    ck.That(ThrewType(env, CallAtomics(env, "load", [t.Load(&*env.vs, 1), word.EncodeStringUnchecked(env.names.length)][..])))
    ck.That(ThrewType(env, CallAtomics(env, "store", [t.Load(&*env.vs, 1), word.BoxInt32(4), word.BoxInt32(1)][..])))

    // 6. Reject Function, Proxy, and Array BEFORE mutating field/element.
    _ = CallAtomics(env, "store", [t.Load(&*env.vs, 0), word.EncodeStringUnchecked(f0), word.BoxInt32(321)][..])
    fn_v := FnObj(env, 0, false, realm.IntrinsicId.FunctionProto) else {
        ck.That(false)
        return
    }
    arr_v := Arr(env)
    proxy_sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceProxy, realm.ProtoNull, 0, 2, env.realm.Subspace(), 0)) else {
        ck.That(false)
        return
    }
    proxy_rec := env.ss.GetShape(proxy_sid)
    var oh := runtime.HeapOf(mut *env.s)
    proxy_o := closure.NewObjectCell(mut oh, proxy_sid, &proxy_rec, elements.KindNone, closure.NoSlots[..]) else {
        ck.That(false)
        return
    }
    _ = oh.InitValue(proxy_o.idx, proxy_o.size, 16, arr_v)
    _ = oh.InitValue(proxy_o.idx, proxy_o.size, 24, arr_v)
    proxy_v := word.EncodeObjectUnchecked(proxy_o.idx)
    for bad_obj in [fn_v, proxy_v, arr_v] {
        t.Store(mut *env.vs, 6, bad_obj)
        ck.That(ThrewType(env, SharedWriteByKey(env, &t, 0, 6, k_f0, true)))
        ck.That(ThrewType(env, CallAtomics(env, "store", [t.Load(&*env.vs, 0), word.EncodeStringUnchecked(f0), t.Load(&*env.vs, 6)][..])))
        ck.That(CallAtomics(env, "load", [t.Load(&*env.vs, 0), word.EncodeStringUnchecked(f0)][..]) == word.BoxInt32(321))
    }

    // 7. Registered Symbol (SymbolFor) keeps identity; unregistered Symbol with 2-crumb FlatCrumbs (IndexCellSize == 24)
    // description and Slice/Flat/GcLarge strings & GcLarge BigInt publish cleanly via `PushStringPublishEntries`.
    var sym_reg := symbol.SymbolRegistry.New(env.s.pool) else {
        ck.That(false)
        return
    }
    defer sym_reg.Release(env.s.pool)
    reg_key := NewAtom(env, "shared.reg.sym", ck)
    reg_sym := symbol.SymbolFor(mut *env.s, env.atoms, &sym_reg, &hasher, reg_key) else {
        ck.That(false)
        return
    }
    reg_sym_w := word.EncodeSymbolUnchecked(reg_sym)
    ck.That((env.s.bt.CellLoadGc(env.s.c, reg_sym, cage.CellHeaderBytes) & cage.GcPublic) != 0)
    ck.That(CallAtomics(env, "store", [t.Load(&*env.vs, 0), word.EncodeStringUnchecked(f4), reg_sym_w][..]) == reg_sym_w)
    ck.That(CallAtomics(env, "load", [t.Load(&*env.vs, 0), word.EncodeStringUnchecked(f4)][..]) == reg_sym_w)

    // Build a 70-unit (140-byte) UTF-8 flat string -> CharCodeAt(65) allocates a 2-crumb IndexCellSize == 24 FlatCrumbs cell.
    u8_70 := a.Slice[u8](140) else {
        ck.That(false)
        return
    }
    for i in 0..70 {
        u8_70[i * 2] = 0xC3
        u8_70[i * 2 + 1] = 0xA9
    }
    crumb_flat := env.s.NewFlat(u8_70[..]) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 6, word.EncodeStringUnchecked(crumb_flat))
    _ = env.s.CharCodeAt(word.RefIndex(t.Load(&*env.vs, 6)), 65) else {
        ck.That(false)
        return
    }
    crumb_par := word.RefIndex(t.Load(&*env.vs, 6))
    ck.That(env.s.Cells().FlatCrumbs(crumb_par).IsSome())
    crumb_slice := env.s.Substring(crumb_par, 1, 69) else {
        ck.That(false)
        return
    }
    ck.That(env.s.Cells().Form(crumb_slice) == string.FormSlice)
    t.Store(mut *env.vs, 7, word.EncodeStringUnchecked(crumb_slice))
    pub_slice := CallAtomics(env, "store", [t.Load(&*env.vs, 0), word.EncodeStringUnchecked(f2), t.Load(&*env.vs, 7)][..])
    ck.That(word.IsString(pub_slice))
    ck.That((env.s.bt.CellLoadGc(env.s.c, word.RefIndex(pub_slice), cage.CellHeaderBytes) & cage.GcPublic) != 0)

    // Unregistered symbol whose description is a non-public 2-crumb FlatCrumbs string (`IndexCellSize == 24`).
    sym_desc_70 := env.s.NewFlat(u8_70[..]) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 6, word.EncodeStringUnchecked(sym_desc_70))
    _ = env.s.CharCodeAt(word.RefIndex(t.Load(&*env.vs, 6)), 65) else {
        ck.That(false)
        return
    }
    crumb_sym := symbol.NewSymbol(mut *env.s, mut pinned, &hasher, t.Load(&*env.vs, 6)) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 6, word.EncodeSymbolUnchecked(crumb_sym))
    pub_csym := CallAtomics(env, "store", [t.Load(&*env.vs, 0), word.EncodeStringUnchecked(f4), t.Load(&*env.vs, 6)][..])
    ck.That(word.IsSymbol(pub_csym))
    ck.That((env.s.bt.CellLoadGc(env.s.c, word.RefIndex(pub_csym), cage.CellHeaderBytes) & cage.GcPublic) != 0)

    // GcLarge (> 8 KiB) non-ASCII Flat string with FlatCrumbs + GcLarge (> 8 KiB) BigInt published into SharedArray.
    u8_large := a.Slice[u8](8400) else {
        ck.That(false)
        return
    }
    for i in 0..4200 {
        u8_large[i * 2] = 0xC3
        u8_large[i * 2 + 1] = 0xA9
    }
    lg_str := env.s.NewFlat(u8_large[..]) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 6, word.EncodeStringUnchecked(lg_str))
    _ = env.s.CharCodeAt(word.RefIndex(t.Load(&*env.vs, 6)), 4100) else {
        ck.That(false)
        return
    }
    pub_lg_str := CallAtomics(env, "store", [t.Load(&*env.vs, 1), word.BoxInt32(2), t.Load(&*env.vs, 6)][..])
    ck.That(word.IsString(pub_lg_str))
    ck.That((env.s.bt.CellLoadGc(env.s.c, word.RefIndex(pub_lg_str), cage.CellHeaderBytes) & (cage.GcPublic | cage.GcLarge)) == (cage.GcPublic | cage.GcLarge))

    hex_large := a.Slice[u8](16_602) else {
        ck.That(false)
        return
    }
    hex_large[0] = 48
    hex_large[1] = 120
    for i in 2..16_602 {
        hex_large[i] = 102
    }
    hex_str := str.From(hex_large[..]) else { "0" }
    lg_bi := Bi(env, hex_str)
    t.Store(mut *env.vs, 6, lg_bi)
    ck.That((env.s.bt.CellLoadGc(env.s.c, word.RefIndex(lg_bi), cage.CellHeaderBytes) & (cage.GcPublic | cage.GcLarge)) == cage.GcLarge)
    pub_lg_bi := CallAtomics(env, "store", [t.Load(&*env.vs, 1), word.BoxInt32(3), t.Load(&*env.vs, 6)][..])
    ck.That(word.IsBigInt(pub_lg_bi))
    ck.That((env.s.bt.CellLoadGc(env.s.c, word.RefIndex(pub_lg_bi), cage.CellHeaderBytes) & (cage.GcPublic | cage.GcLarge)) == (cage.GcPublic | cage.GcLarge))

    // 8. Missing numeric property lookup must not allocate/intern atoms.
    miss_num := "7654321".AsBytes()
    miss_info := string.InfoOfBytes(miss_num, env.s.secret)
    miss_probe := string.BytesProbe(miss_num)
    ck.That(env.atoms.Find(env.s.Cells(), &miss_probe, miss_info.Key(env.s.secret)).IsNone())
    ck.That(!ResolveSharedSlotKey(&*env, word.RefIndex(t.Load(&*env.vs, 0)), prop.PropertyKey.Index(i: 7_654_321)).found)
    ck.That(env.atoms.Find(env.s.Cells(), &miss_probe, miss_info.Key(env.s.secret)).IsNone())

    // 9. Atomics.compareExchange: Int32(3) vs Double(3.0), NaN vs NaN, and TermPending -> word.Term.
    _ = CallAtomics(env, "store", [t.Load(&*env.vs, 0), word.EncodeStringUnchecked(f0), word.BoxInt32(3)][..])
    ck.That(CallAtomics(env, "compareExchange", [t.Load(&*env.vs, 0), word.EncodeStringUnchecked(f0), word.Box(3.0), word.CanonicalNaN][..]) == word.BoxInt32(3))
    ck.That(word.IsCanonicalNaN(CallAtomics(env, "load", [t.Load(&*env.vs, 0), word.EncodeStringUnchecked(f0)][..])))
    ck.That(word.IsCanonicalNaN(CallAtomics(env, "compareExchange", [t.Load(&*env.vs, 0), word.EncodeStringUnchecked(f0), word.CanonicalNaN, word.BoxInt32(9)][..])))
    ck.That(CallAtomics(env, "load", [t.Load(&*env.vs, 0), word.EncodeStringUnchecked(f0)][..]) == word.BoxInt32(9))

    // Verify heap walk and string/symbol invariants across the populated heap (including published 2-crumb FlatCrumbs & large cells).
    var sums := verify.ShapeChecksums.New(4096, 32) else {
        ck.That(false)
        return
    }
    defer sums.Release()
    no_hooks := cx.NoVerifyHooks
    CheckHv1Env(&*env, a, &no_hooks, &sums, ck)

    // TermPending inside slow retry loop of CompareExchange returns word.Term (never InternalError).
    r1 := env.s.NewFlat("term_".AsBytes()) else {
        ck.That(false)
        return
    }
    r2 := env.s.NewFlat("rope_payload".AsBytes()) else {
        ck.That(false)
        return
    }
    term_rope := env.s.Concat(r1, r2) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 6, word.EncodeStringUnchecked(term_rope))
    runtime.RaiseTermForTest(&*env)
    ck.That(CallAtomics(env, "compareExchange", [t.Load(&*env.vs, 0), word.EncodeStringUnchecked(f0), word.Box(3.0), word.BoxInt32(1)][..]) == word.Term)
    ck.That(CallAtomics(env, "compareExchange", [t.Load(&*env.vs, 0), word.EncodeStringUnchecked(f2), t.Load(&*env.vs, 6), word.BoxInt32(1)][..]) == word.Term)
}

test "L6-28 A13 + 04 3.2 SharedStruct & SharedArray validation, publication, and Atomics" (sys: &System) {
    Assert(try WithEnv(sys, BodySharedStructA13AndAtomics))
}

// ---- 8-writer 8-reader 64-bit tear test ----

const TearMask: u64 = 0xA5A5_5A5A
const TearWriters: u32 = 8
const TearReaders: u32 = 8
const TearIters: u32 = 4000

TearPairOk(w: word.Value): bool {
    hi := w >> 32
    lo := w & 0xFFFF_FFFF
    return (hi ^ TearMask) == lo
}

TearWriter(
    io: Io,
    c: &cage.Cage,
    ss_idx: u32,
    ss_size: u64,
    ss_off: u64,
    ss_off_seq: u64,
    sa_idx: u32,
    sa_size: u64,
    sa_off: u64,
    sa_off_seq: u64,
    tid: u32,
    writers_done: &atomic.Atomic[u32],
    errors: &atomic.Atomic[u32],
) {
    var i: u32 = 0
    for i < TearIters {
        // Upper 32 bits in [0x0001_0000 .. 0x0FFF_FFFF] stays outside NaN-boxing 0xFFF8..0xFFFF tag space;
        // lower 32 bits differ from upper 32 bits via TearMask so any 32-bit tear mismatches on read.
        tag := u64(0x0001_0000) +% (u64(tid) << 20) +% u64(i)
        val := (tag << 32) | (tag ^ TearMask)
        if !c.StoreAlignedWordRelaxed(ss_idx, ss_size, ss_off, val) {
            _ = errors.FetchAdd(1, atomic.AcqRel)
        }
        if !c.StoreAlignedWordRelaxed(sa_idx, sa_size, sa_off, val) {
            _ = errors.FetchAdd(1, atomic.AcqRel)
        }
        if (i & 3) == 0 {
            if !c.StoreAlignedWordSeqCst(ss_idx, ss_size, ss_off_seq, val) {
                _ = errors.FetchAdd(1, atomic.AcqRel)
            }
            if !c.StoreAlignedWordSeqCst(sa_idx, sa_size, sa_off_seq, val) {
                _ = errors.FetchAdd(1, atomic.AcqRel)
            }
        } else if (i & 3) == 1 {
            ex_ss := c.ExchangeAlignedWordSeqCst(ss_idx, ss_size, ss_off_seq, val)
            if !ex_ss.ok || !TearPairOk(ex_ss.prev) {
                _ = errors.FetchAdd(1, atomic.AcqRel)
            }
            ex_sa := c.ExchangeAlignedWordSeqCst(sa_idx, sa_size, sa_off_seq, val)
            if !ex_sa.ok || !TearPairOk(ex_sa.prev) {
                _ = errors.FetchAdd(1, atomic.AcqRel)
            }
        } else {
            cur_ss := c.LoadAlignedWordSeqCst(ss_idx, ss_size, ss_off_seq)
            if !cur_ss.ok || !TearPairOk(cur_ss.val) {
                _ = errors.FetchAdd(1, atomic.AcqRel)
            }
            cas_ss := c.CompareExchangeAlignedWordSeqCst(ss_idx, ss_size, ss_off_seq, cur_ss.val, val)
            if !cas_ss.ok || !TearPairOk(cas_ss.prev) {
                _ = errors.FetchAdd(1, atomic.AcqRel)
            }
            cur_sa := c.LoadAlignedWordSeqCst(sa_idx, sa_size, sa_off_seq)
            if !cur_sa.ok || !TearPairOk(cur_sa.val) {
                _ = errors.FetchAdd(1, atomic.AcqRel)
            }
            cas_sa := c.CompareExchangeAlignedWordSeqCst(sa_idx, sa_size, sa_off_seq, cur_sa.val, val)
            if !cas_sa.ok || !TearPairOk(cas_sa.prev) {
                _ = errors.FetchAdd(1, atomic.AcqRel)
            }
        }
        if (i & 255) == 255 {
            _ = io.Yield() else {}
        }
        i = i +% 1
    }
    _ = writers_done.FetchAdd(1, atomic.AcqRel)
}

TearReader(
    io: Io,
    c: &cage.Cage,
    ss_idx: u32,
    ss_size: u64,
    ss_off: u64,
    ss_off_seq: u64,
    sa_idx: u32,
    sa_size: u64,
    sa_off: u64,
    sa_off_seq: u64,
    writers_done: &atomic.Atomic[u32],
    errors: &atomic.Atomic[u32],
) {
    var reads: u32 = 0
    for {
        r_ss := c.LoadAlignedWordRelaxed(ss_idx, ss_size, ss_off)
        if !r_ss.ok || !TearPairOk(r_ss.val) {
            _ = errors.FetchAdd(1, atomic.AcqRel)
            return
        }
        r_sa := c.LoadAlignedWordRelaxed(sa_idx, sa_size, sa_off)
        if !r_sa.ok || !TearPairOk(r_sa.val) {
            _ = errors.FetchAdd(1, atomic.AcqRel)
            return
        }
        s_ss := c.LoadAlignedWordSeqCst(ss_idx, ss_size, ss_off_seq)
        if !s_ss.ok || !TearPairOk(s_ss.val) {
            _ = errors.FetchAdd(1, atomic.AcqRel)
            return
        }
        s_sa := c.LoadAlignedWordSeqCst(sa_idx, sa_size, sa_off_seq)
        if !s_sa.ok || !TearPairOk(s_sa.val) {
            _ = errors.FetchAdd(1, atomic.AcqRel)
            return
        }
        if writers_done.Load(atomic.Acquire) >= TearWriters {
            return
        }
        reads = reads +% 1
        if (reads & 255) == 255 {
            _ = io.Yield() else {}
        }
    }
}

BodyA12TearTest(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks): void {
    _ = a
    f0 := NewAtom(env, "w", ck)
    f1 := NewAtom(env, "seq", ck)
    field_atoms: [2]u32 = [f0, f1]
    ss_sid := env.ss.CreateSharedStructShape(0xBB01, word.Null, field_atoms[..], shape.AttrWritable | shape.AttrEnumerable) else {
        ck.That(false)
        return
    }
    ss_rec := env.ss.GetShape(ss_sid)
    ss_idx := exotic.SharedStructCreate(mut *env.s.public, env.s.c, env.s.tbl, env.s.pool, mut *env.s.bt, mut *env.s.chunks, &*env.s.agent_cx, ss_sid, &ss_rec) else {
        ck.That(false)
        return
    }
    ss_size := exotic.SharedStructCellSize(2)
    ss_off := exotic.SharedStructFieldOffset(0)
    ss_off_seq := exotic.SharedStructFieldOffset(1)

    sa_sid := env.ss.GetOrCreateSharedArrayShape(word.Null) else {
        ck.That(false)
        return
    }
    sa_rec := env.ss.GetShape(sa_sid)
    sa_idx := exotic.SharedArrayCreate(mut *env.s.public, env.s.c, env.s.tbl, env.s.pool, mut *env.s.bt, mut *env.s.chunks, &*env.s.agent_cx, sa_sid, &sa_rec, 2) else {
        ck.That(false)
        return
    }
    sa_size := exotic.SharedArrayCellSize(2)
    sa_off := exotic.SharedArrayElementOffset(0)
    sa_off_seq := exotic.SharedArrayElementOffset(1)

    // Initialize all relaxed & seq-cst words to a valid untorn pair before launching readers.
    init_tag: u64 = 0x0001_FFFF
    init_val := (init_tag << 32) | (init_tag ^ TearMask)
    ck.That(env.s.c.StoreAlignedWordRelaxed(ss_idx, ss_size, ss_off, init_val))
    ck.That(env.s.c.StoreAlignedWordRelaxed(ss_idx, ss_size, ss_off_seq, init_val))
    ck.That(env.s.c.StoreAlignedWordRelaxed(sa_idx, sa_size, sa_off, init_val))
    ck.That(env.s.c.StoreAlignedWordRelaxed(sa_idx, sa_size, sa_off_seq, init_val))

    writers_done := atomic.Atomic[u32].New(0)
    errors := atomic.Atomic[u32].New(0)
    io := sys.io
    scope sc := io.Scope() {
        var r: u32 = 0
        for r < TearReaders {
            sc.go TearReader(io, env.s.c, ss_idx, ss_size, ss_off, ss_off_seq, sa_idx, sa_size, sa_off, sa_off_seq, &writers_done, &errors)
            r = r +% 1
        }
        var w: u32 = 0
        for w < TearWriters {
            sc.go TearWriter(io, env.s.c, ss_idx, ss_size, ss_off, ss_off_seq, sa_idx, sa_size, sa_off, sa_off_seq, w, &writers_done, &errors)
            w = w +% 1
        }
    }
    ck.That(writers_done.Load(atomic.Acquire) == TearWriters)
    ck.That(errors.Load(atomic.Acquire) == 0)
}

test "L6-28 A12 tear test: 8 writers and 8 readers on SharedStruct and SharedArray" (sys: &System) {
    Assert(try WithEnv(sys, BodyA12TearTest))
}

// ---- Publish-all + PublicGC + heap-walk stress across agents & non-empty SharedArray ----

const TestUnbounded: u64 = 0xFFFF_FFFF_FFFF_FFFF

CheckHv1At(p: &halo.NurseryParts, n: &halo.Nursery, a: &Arena, hooks: &cx.VerifyHooks, sums: &verify.ShapeChecksums, ck: mut string.Checks) {
    hv := walk.HeapView(c: p.c, bt: &*p.bt, shapes: p.layouts.shapes, types: p.layouts.types, open_top: n.OpenTop(&*p.agent_cx), open_block: n.OpenBlock())
    rep := verify.VerifyHeap(a, &hv, hooks, sums) else {
        ck.That(false)
        return
    }
    ck.That(rep.fault == walk.Fault.None && rep.Ok())
}

CheckHv1BeforeSweep(p: &halo.NurseryParts, n: &halo.Nursery, a: &Arena, hooks: &cx.VerifyHooks, sums: &verify.ShapeChecksums, ck: mut string.Checks) {
    CheckHv1At(p, n, a, hooks, sums, ck)
}

CheckHv1AfterSweep(p: &halo.NurseryParts, n: &halo.Nursery, a: &Arena, hooks: &cx.VerifyHooks, sums: &verify.ShapeChecksums, ck: mut string.Checks) {
    CheckHv1At(p, n, a, hooks, sums, ck)
}

CheckHv1AfterFinish(p: &halo.NurseryParts, n: &halo.Nursery, a: &Arena, hooks: &cx.VerifyHooks, sums: &verify.ShapeChecksums, ck: mut string.Checks) {
    CheckHv1At(p, n, a, hooks, sums, ck)
}

RunStressPublicCycle(
    hooks: &cx.VerifyHooks,
    sums: &verify.ShapeChecksums,
    pub_gc: &halo.PublicGC,
    tbl: &vm.ReservationTable,
    n: mut halo.Nursery,
    p: mut halo.NurseryParts,
    r: mut halo.NurseryRoots[runtime.AgentRoots],
    a: &Arena,
    ck: mut string.Checks,
) {
    var s := sync.EngineSync.New()
    c_num := pub_gc.BeginPublicCycle(p.c, &*p.bt, p.layouts)
    ck.That(c_num != 0)
    halo.SyncPublicCycle(mut *p, mut *r)
    if p.cycle.Phase() == halo.PhaseIdle {
        _ = n.StartMarking(a, mut *p, mut *r)
    }
    if p.cycle.Phase() == halo.PhaseMarking {
        _ = halo.MarkStep(mut *p, TestUnbounded)
        _ = halo.FinishMarking(mut *p)
    }
    ck.That(pub_gc.proto.AllReported(mut s, c_num))
    _ = pub_gc.DrainWorklistStep(p.c, &*p.bt, p.layouts, TestUnbounded)
    _ = pub_gc.RescanPublicBlocks(p.c, &*p.bt, p.layouts)
    for {
        seq_b := pub_gc.proto.WorkSeq(mut s)
        rnd := pub_gc.proto.StartDrainRound(mut s)
        halo.SyncPublicCycle(mut *p, mut *r)
        ck.That(pub_gc.proto.AllAcked(mut s, c_num, rnd))
        if pub_gc.proto.WorkSeq(mut s) == seq_b && pub_gc.work.Len() == 0 && !pub_gc.HasPublicRescan(&*p.bt) {
            break
        }
        pub_gc.proto.ResumeMarking(mut s)
        _ = pub_gc.DrainWorklistStep(p.c, &*p.bt, p.layouts, TestUnbounded)
        _ = pub_gc.RescanPublicBlocks(p.c, &*p.bt, p.layouts)
    }
    for {
        seq_b := pub_gc.proto.WorkSeq(mut s)
        mseq_b := pub_gc.proto.PubMarkSeq(mut s)
        wrnd := pub_gc.proto.EnterWeakWait(mut s)
        halo.SyncPublicCycle(mut *p, mut *r)
        ck.That(pub_gc.proto.AllWeakWakeAcked(mut s, c_num, wrnd))
        if pub_gc.proto.WorkSeq(mut s) == seq_b && pub_gc.proto.PubMarkSeq(mut s) == mseq_b && pub_gc.work.Len() == 0 {
            break
        }
        pub_gc.proto.ResumeMarking(mut s)
        _ = pub_gc.DrainWorklistStep(p.c, &*p.bt, p.layouts, TestUnbounded)
        _ = pub_gc.RescanPublicBlocks(p.c, &*p.bt, p.layouts)
    }
    pub_gc.proto.EnterWeakClear(mut s)
    halo.SyncPublicCycle(mut *p, mut *r)
    ck.That(pub_gc.proto.AllWeakCleared(mut s, c_num))
    CheckHv1BeforeSweep(&*p, &*n, a, hooks, sums, ck)
    pub_gc.proto.EnterSweep(mut s)
    halo.SyncPublicCycle(mut *p, mut *r)
    _ = pub_gc.SweepPublicSpace(p.c, tbl, mut *p.bt, mut *p.chunks, p.layouts)
    CheckHv1AfterSweep(&*p, &*n, a, hooks, sums, ck)
    pub_gc.proto.FinishCycle(mut s)
    halo.SyncPublicCycle(mut *p, mut *r)
    if p.cycle.Phase() != halo.PhaseIdle {
        n.FinishCycle(a, mut *p, mut *r)
    }
    CheckHv1AfterFinish(&*p, &*n, a, hooks, sums, ck)
}

CheckHv1Env(env: &runtime.Env, a: &Arena, hooks: &cx.VerifyHooks, sums: &verify.ShapeChecksums, ck: mut string.Checks) {
    hv := walk.HeapView(c: env.s.c, bt: &*env.s.bt, shapes: env.ss.Table(), types: env.types, open_top: env.s.nursery.OpenTop(&*env.s.agent_cx), open_block: env.s.nursery.OpenBlock())
    rep := verify.VerifyHeap(a, &hv, hooks, sums) else {
        ck.That(false)
        return
    }
    ck.That(rep.fault == walk.Fault.None && rep.Ok())
}

CheckHv1Initial(env: &runtime.Env, a: &Arena, hooks: &cx.VerifyHooks, sums: &verify.ShapeChecksums, ck: mut string.Checks) {
    CheckHv1Env(env, a, hooks, sums, ck)
}

CheckHv1BeforeCycle(env: &runtime.Env, a: &Arena, hooks: &cx.VerifyHooks, sums: &verify.ShapeChecksums, ck: mut string.Checks) {
    CheckHv1Env(env, a, hooks, sums, ck)
}

CheckHv1AfterCycle(env: &runtime.Env, a: &Arena, hooks: &cx.VerifyHooks, sums: &verify.ShapeChecksums, ck: mut string.Checks) {
    CheckHv1Env(env, a, hooks, sums, ck)
}

view struct Pc2Run {
    sys: &System
    ck: string.Checks
}

Pc2WithEnv(sys: &System): string.HeapError!bool {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var no_input: [1]u8 = [0]
    var run := Pc2Run(sys: sys, ck: string.Checks.New())
    try string.RunOnHeap(&a, no_input[0..0], TestSecret, Pc2EnvOnHeap, mut run)
    return run.ck.AllHeld()
}

Pc2EnvOnHeap(input: []u8, a: &Arena, s: mut string.StrHeap, henv: &string.HeapEnv, run: mut Pc2Run): string.HeapError!void {
    _ = input
    var ss_store := trusted.ClusterTrustedAlloc.New(henv.pool, trusted.UnlimitedTrustedBytes)
    defer { _ = ss_store.Release() }
    var ss := try shape.ShapeSpace.New(henv.pool, &ss_store, 4096, 64, cx.NoChecksHooks)
    defer { _ = ss.Release() }
    var talloc := trusted.AgentTrustedAlloc.New(henv.pool, 262_144)
    defer { _ = talloc.Release() }
    s.agent_cx.agent_id = TestAgent
    state := s.state
    var agent := try shape.AgentShapes.New(&talloc, state, TestAgent)
    defer agent.Release()

    var pub_pool := try halo.PublicBlockPool.New()
    defer pub_pool.Release()
    var pub_gc := try halo.PublicGC.New(&pub_pool, 1024)
    defer pub_gc.Release()

    var cyc := try halo.OldCycle.New(a, henv.pool, TestAgent, s.old.SweepEpoch(), 1024)
    defer cyc.Release()
    cyc.AttachPublicGC(&pub_gc, TestAgent)
    var es := sync.EngineSync.New()
    _ = pub_gc.proto.Join(mut es, TestAgent)

    var r1 := try realm.Realm.NewWithStores(a, &ss, none, 1, 0, TestAgent, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), TestSecret, s.c, 256)
    defer r1.Release()
    r1.SetSharedMemory(true)
    names := try runtime.InternNames(mut *s, henv.atoms)
    var vs := try stack.VmStack.New(stack.DefaultVmStackReserveBytes, stack.DefaultVmStackInitCommitBytes)
    defer vs.Release()
    var ct := try trusted.CodeTable.New(1024, 1024)
    defer ct.Release()
    if !runtime.StartAgentLimits(mut *s.agent_cx, henv.pk, &vs) {
        fail vm.Unsupported
    }
    var fns := List[runtime.NativeFn].New(a)
    for n in Natives {
        try fns.Push(n.call)
    }
    natives := try runtime.RegisterNatives(mut ct, fns.Items())
    var out := List[u8].New(a)
    var trem := halo.TrustedRemembered.New(a)
    defer trem.Close()
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    try cell.PopulateInstanceTypeTable(mut types)
    try closure.RegisterClosureTypes(mut types)
    try exotic.RegisterExoticTypes(mut types)
    try string.RegisterTypes(mut types)
    try elements.RegisterStoreTypes(mut types)
    try bigint.RegisterTypes(mut types)
    var jobs := runtime.JobQueue.New(a)
    var env := runtime.Env(
        s: mut *s,
        pk: henv.pk,
        cycle: mut cyc,
        ss: &ss,
        agent: some(&agent),
        atoms: henv.atoms,
        realm: mut r1,
        names: names,
        call: runtime.Call,
        vs: mut vs,
        code: mut ct,
        ray: none,
        tier: none,
        first_glint_budget: none,
        natives: natives,
        out: mut out,
        script: none,
        scratch: a,
        jobs: mut jobs,
        trusted_rem: mut trem,
        types: &types,
        after_collect: none,
        proxy: none,
        clock: none,
        symbol_reg: none,
        hash_gen: none,
        pinned_syms: none,
        random_state: runtime.RandomState.Default(),
        global_object: word.Undefined,
        root_scope: none,
        interrupt_hooks: trusted.NoInterruptHooks,
        host_event_loop: none,
        module_hooks: none,
    )
    BodyPc2PublishAllHv1(mut env, &pub_gc, a, run.sys, mut run.ck)
}

BodyPc2PublishAllHv1(env: mut runtime.Env, pub_gc: &halo.PublicGC, a: &Arena, sys: &System, ck: mut string.Checks): void {
    _ = sys

    // Extra public block allocators modeling agents 2 and 3 allocating SharedStructs & SharedArrays concurrently/across agents.
    var pub_a2 := halo.PublicBlockAllocator.New(a, 2)
    defer pub_a2.Close()
    var pub_a3 := halo.PublicBlockAllocator.New(a, 3)
    defer pub_a3.Close()
    var cx_a2 := cx.NewCx()
    cx_a2.cage_base = env.s.c.ObjBase()
    cx_a2.agent_id = 2
    var cx_a3 := cx.NewCx()
    cx_a3.cage_base = env.s.c.ObjBase()
    cx_a3.agent_id = 3

    f_val := NewAtom(env, "val", ck)
    f_next := NewAtom(env, "next", ck)
    field_atoms: [2]u32 = [f_val, f_next]
    ss_sid := env.ss.CreateSharedStructShape(0xCC01, word.Null, field_atoms[..], shape.AttrWritable | shape.AttrEnumerable) else {
        ck.That(false)
        return
    }
    ss_rec := env.ss.GetShape(ss_sid)
    sa_sid := env.ss.GetOrCreateSharedArrayShape(word.Null) else {
        ck.That(false)
        return
    }
    sa_rec := env.ss.GetShape(sa_sid)

    temps_init: [20]word.Value = [word.Undefined; 20]
    t := runtime.ReserveTopWith(env, temps_init[..]) else {
        ck.That(false)
        return
    }
    defer runtime.Release(env, t)

    var sums := verify.ShapeChecksums.New(4096, 32) else {
        ck.That(false)
        return
    }
    defer sums.Release()
    hooks := cx.VerifyHooks(ctx: env.ss.VerifyCtx(), shape_checksum: some(shape.ShapeChecksumHook), check_object: none, check_shape: some(shape.VerifyShapeS13Hook))
    CheckHv1Initial(&*env, a, &hooks, &sums, ck)

    // Allocate a GcLarge SharedArray (> 8 KiB: 1200 elements) rooted in t[18] across PublicGC + heap-walk cycles.
    large_sa := exotic.SharedArrayCreate(mut *env.s.public, env.s.c, env.s.tbl, env.s.pool, mut *env.s.bt, mut *env.s.chunks, &*env.s.agent_cx, sa_sid, &sa_rec, 1200) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 18, word.EncodeObjectUnchecked(large_sa))
    ck.That((env.s.bt.CellLoadGc(env.s.c, large_sa, cage.CellHeaderBytes) & (cage.GcPublic | cage.GcLarge)) == (cage.GcPublic | cage.GcLarge))

    // Run 6 cycles allocating SharedStructs + non-empty SharedArrays across agents, publishing nursery strings & BigInts,
    // triggering PublicGC + heap walk after every cycle.
    for round in 0..6 {
        s1 := exotic.SharedStructCreate(mut *env.s.public, env.s.c, env.s.tbl, env.s.pool, mut *env.s.bt, mut *env.s.chunks, &*env.s.agent_cx, ss_sid, &ss_rec) else {
            ck.That(false)
            return
        }
        s2 := exotic.SharedStructCreate(mut pub_a2, env.s.c, env.s.tbl, env.s.pool, mut *env.s.bt, mut *env.s.chunks, &cx_a2, ss_sid, &ss_rec) else {
            ck.That(false)
            return
        }
        sa3 := exotic.SharedArrayCreate(mut pub_a3, env.s.c, env.s.tbl, env.s.pool, mut *env.s.bt, mut *env.s.chunks, &cx_a3, sa_sid, &sa_rec, 8) else {
            ck.That(false)
            return
        }

        base_slot := Cast[u64](round) * 3
        t.Store(mut *env.vs, base_slot, word.EncodeObjectUnchecked(s1))
        t.Store(mut *env.vs, base_slot +% 1, word.EncodeObjectUnchecked(s2))
        t.Store(mut *env.vs, base_slot +% 2, word.EncodeObjectUnchecked(sa3))

        // Publish a nursery rope into s1.val and a nursery BigInt into sa3[round % 8], plus link s1.next = s2 and large_sa[1199] = s1.
        p1 := env.s.NewFlat("pc2_".AsBytes()) else {
            ck.That(false)
            return
        }
        p2 := env.s.NewFlat("shared_rope_payload_0123456789_abcdef".AsBytes()) else {
            ck.That(false)
            return
        }
        rope := env.s.Concat(p1, p2) else {
            ck.That(false)
            return
        }
        stored_r := CallAtomics(env, "store", [t.Load(&*env.vs, base_slot), word.EncodeStringUnchecked(f_val), word.EncodeStringUnchecked(rope)][..])
        ck.That(word.IsString(stored_r))
        _ = CallAtomics(env, "store", [t.Load(&*env.vs, base_slot), word.EncodeStringUnchecked(f_next), t.Load(&*env.vs, base_slot +% 1)][..])
        _ = CallAtomics(env, "store", [t.Load(&*env.vs, 18), word.BoxInt32(1199), t.Load(&*env.vs, base_slot)][..])
        bi := Bi(env, "1000003777")
        stored_b := CallAtomics(env, "store", [t.Load(&*env.vs, base_slot +% 2), word.BoxInt32(Trunc[i32](round % 8)), bi][..])
        ck.That(word.IsBigInt(stored_b))

        // Heap walk check before PublicGC cycle.
        CheckHv1BeforeCycle(&*env, a, &hooks, &sums, ck)

        // Publish-all / nursery + public GC cycle under active attachments, preserving all realm & stack roots.
        layouts := halo.Layouts(shapes: env.ss.Table(), types: env.types)
        var src := runtime.AgentRoots.Of(mut *env.realm, mut *env.jobs, env.ss, env.agent)
        var parts := halo.NurseryParts(
            c: env.s.c,
            tbl: env.s.tbl,
            pool: env.s.pool,
            bt: mut *env.s.bt,
            chunks: mut *env.s.chunks,
            old: mut *env.s.old,
            bctx: mut *env.s.bctx,
            agent_cx: mut *env.s.agent_cx,
            layouts: layouts,
            state: some(env.s.state),
            cycle: mut *env.cycle,
            large: mut *env.s.large,
        )
        var nr := halo.NurseryRoots[runtime.AgentRoots](vs: mut *env.vs, code_table: &*env.code, source: mut src, trusted_rem: mut *env.trusted_rem)
        RunStressPublicCycle(&hooks, &sums, pub_gc, env.s.tbl, mut *env.s.nursery, mut parts, mut nr, a, ck)

        // Full heap walk after every cycle (covers SharedStructs across agents AND non-empty SharedArrays).
        CheckHv1AfterCycle(&*env, a, &hooks, &sums, ck)
    }
    ck.That(true)
}

test "L6-28 PC2 publish-all + PublicGC + HV1 stress across agents and non-empty SharedArray" (sys: &System) {
    Assert(try Pc2WithEnv(sys))
}
