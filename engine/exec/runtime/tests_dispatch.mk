// Why: TypedArray element access, ProxyHooks trap dispatch, and the iterator protocol
// must remain sound across all kinds, edge cases, and moving GC during callbacks.
// What: unit tests for typedarray_access.mk, proxy_hooks.mk, and iterator.mk.
// How: tests all 12 TypedArray kinds, AUTO resizable buffers, all 13 Proxy traps, and
// GetIterator/IteratorStepValue/IteratorClose under forced nursery collections.

import oct_heap.cage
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
import stdmath = std.math

/// Allocates an `InstanceArrayBuffer` with optional initial `byte_len` and `max_byte_len` (resizable when true).
MakeTestBuffer(env: mut Env, byte_len: u64, max_byte_len: u64, resizable: bool): ?u32 {
    alloc_len := if resizable && max_byte_len > byte_len { max_byte_len } else { byte_len }
    words := Trunc[u32]((alloc_len +% 3) >> 2)
    t := ReserveTop(env, 2) else {
        return none
    }
    defer Release(env, t)
    var h := HeapOf(mut *env.s)
    var store_idx: u32 = 0
    if words > 0 {
        sv := elements.NewLatticeStore(mut h, elements.KindPackedInt32, words, 0, 0) else {
            return none
        }
        store_idx = sv.idx
    }
    sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceArrayBuffer, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), 0, 1, env.realm.Subspace(), 0)) else {
        return none
    }
    rec := env.ss.GetShape(sid)
    h = HeapOf(mut *env.s)
    buf := closure.NewObjectCell(mut h, sid, &rec, elements.KindPackedInt32, closure.NoSlots[..]) else {
        return none
    }
    if store_idx != 0 && !h.StoreRef32(buf.idx, cage.ObjectHeaderBytes, cage.OffElements, store_idx) {
        return none
    }
    var meta := (byte_len & 0x7FFF_FFFF) | ((max_byte_len & 0x7FFF_FFFF) << 32)
    if resizable {
        meta = meta | (u64(1) << 63)
    }
    if !h.StoreRaw64(buf.idx, buf.size, cage.ObjectHeaderBytes, meta) {
        return none
    }
    return some(buf.idx)
}

/// Allocates a TypedArray view over `buf_idx` (`auto_len = true` stores `TaAutoLength`).
MakeTestTypedArray(env: mut Env, inst_type: u16, buf_idx: u32, byte_offset: u64, elem_len: u64, auto_len: bool): ?u32 {
    bw := word.EncodeObject(buf_idx) else {
        return none
    }
    t := ReserveTopWith(env, [bw][..]) else {
        return none
    }
    defer Release(env, t)
    sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(inst_type, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), 0, 4, env.realm.Subspace(), 0)) else {
        return none
    }
    rec := env.ss.GetShape(sid)
    ek := elements.KindTypedFirst +% Trunc[u8](inst_type -% cell.InstanceInt8Array)
    var h := HeapOf(mut *env.s)
    ta := closure.NewObjectCell(mut h, sid, &rec, ek, closure.NoSlots[..]) else {
        return none
    }
    b_cur := t.Load(&*env.vs, 0)
    if !h.InitValue(ta.idx, ta.size, OffTaBuffer, b_cur) {
        return none
    }
    shift := match inst_type {
        cell.InstanceInt8Array | cell.InstanceUint8Array | cell.InstanceUint8ClampedArray { u64(0) }
        cell.InstanceInt16Array | cell.InstanceUint16Array | cell.InstanceFloat16Array { u64(1) }
        cell.InstanceInt32Array | cell.InstanceUint32Array | cell.InstanceFloat32Array { u64(2) }
        _ { u64(3) }
    }
    byte_len := if auto_len { AutoLength } else { elem_len << shift }
    arr_len := if auto_len { AutoLength } else { elem_len }
    if !h.StoreRaw64(ta.idx, ta.size, OffTaByteOffset, byte_offset) ||
        !h.StoreRaw64(ta.idx, ta.size, OffTaByteLength, byte_len) ||
        !h.StoreRaw64(ta.idx, ta.size, OffTaArrayLength, arr_len) {
        return none
    }
    return some(ta.idx)
}

TestSetBufferLength(env: mut Env, buf_idx: u32, new_len: u64, detached: bool) {
    meta := env.s.bt.CellLoadValue(env.s.c, buf_idx, cage.ObjectHeaderBytes +% 8, cage.ObjectHeaderBytes)
    max_len := (meta >> 32) & 0x7FFF_FFFF
    resiz := meta & (u64(1) << 63)
    var next := (new_len & 0x7FFF_FFFF) | ((max_len & 0x7FFF_FFFF) << 32) | resiz
    if detached {
        next = next | (u64(1) << 31)
    }
    _ = env.s.bt.CellStoreValue(env.s.c, buf_idx, cage.ObjectHeaderBytes +% 8, cage.ObjectHeaderBytes, next)
    if detached {
        var h := HeapOf(mut *env.s)
        _ = h.StoreRef32(buf_idx, cage.ObjectHeaderBytes, cage.OffElements, 0)
    }
}

TestKey(env: mut Env, s: str): ?prop.PropertyKey {
    a := Atom(env, s) else {
        return none
    }
    return some(NamedKey(env, a))
}

TestPropKey(env: mut Env, s: str): ?prop.PropertyKey {
    return TestKey(env, s)
}

/// Native `valueOf` helper 0: triggers moving nursery GC (`Safepoint`) and returns `42`.
ValueOfGcFn(env: mut Env, fp: u64): word.Value {
    _ = fp
    env.s.agent_cx.collect_due = 1
    Safepoint(env)
    return word.BoxInt32(42)
}

/// Native `valueOf` helper 1: detaches the ArrayBuffer stored in `env.s.agent_cx.pending` and returns `77`.
ValueOfDetachFn(env: mut Env, fp: u64): word.Value {
    _ = fp
    bw := env.s.agent_cx.pending
    env.s.agent_cx.pending = word.Undefined
    if word.IsObject(bw) {
        TestSetBufferLength(env, word.RefIndex(bw), 0, true)
    }
    return word.BoxInt32(77)
}

/// Native `valueOf` helper 2: throws a TypeError.
ValueOfThrowFn(env: mut Env, fp: u64): word.Value {
    _ = fp
    return ThrowIn(env, ErrorKind.TypeError, "valueOf threw")
}

const TaValueOfNatives: [3]NativeFn = [ValueOfGcFn, ValueOfDetachFn, ValueOfThrowFn]

// ============================================================================
// 1. TypedArray ShapeFlagIntegerIndexed dispatch tests
// ============================================================================

TypedArrayCanonicalNumericTests(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    _ = fx
    k0 := TestPropKey(env, "0") else {
        ck.That(false)
        return
    }
    if n := CanonicalNumericIndex(&*env, k0) {
        ck.That(n == 0.0)
    } else {
        ck.That(false)
    }
    k_neg0 := TestPropKey(env, "-0") else {
        ck.That(false)
        return
    }
    if n := CanonicalNumericIndex(&*env, k_neg0) {
        ck.That(n == 0.0 && (n.Bits() >> 63) == 1)
    } else {
        ck.That(false)
    }
    k_neg1 := TestPropKey(env, "-1") else {
        ck.That(false)
        return
    }
    if n := CanonicalNumericIndex(&*env, k_neg1) {
        ck.That(n == -1.0)
    } else {
        ck.That(false)
    }
    k_frac := TestPropKey(env, "1.5") else {
        ck.That(false)
        return
    }
    if n := CanonicalNumericIndex(&*env, k_frac) {
        ck.That(n == 1.5)
    } else {
        ck.That(false)
    }
    k_nan := TestPropKey(env, "NaN") else {
        ck.That(false)
        return
    }
    if n := CanonicalNumericIndex(&*env, k_nan) {
        ck.That(stdmath.IsNan(n))
    } else {
        ck.That(false)
    }
    k_inf := TestPropKey(env, "Infinity") else {
        ck.That(false)
        return
    }
    if n := CanonicalNumericIndex(&*env, k_inf) {
        ck.That(stdmath.IsInf(n) && n > 0.0)
    } else {
        ck.That(false)
    }
    bads := ["01", " 0", "+0", "0 ", "foo", ""]
    for bad in bads[..] {
        kb := TestPropKey(env, bad) else {
            ck.That(false)
            return
        }
        ck.That(CanonicalNumericIndex(&*env, kb).IsNone())
    }
}

test "TypedArray CanonicalNumericIndex covers -0, fractions, NaN, Infinity and non-canonical strings" (sys: &System) {
    Assert(WithEnv(sys, TypedArrayCanonicalNumericTests).Must())
}

TypedArrayAllKindsTests(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    _ = fx
    buf := MakeTestBuffer(env, 32, 32, false) else {
        ck.That(false)
        return
    }
    bw := word.EncodeObjectUnchecked(buf)
    t := ReserveTopWith(env, [bw, word.Undefined, word.Undefined][..]) else {
        ck.That(false)
        return
    }
    defer Release(env, t)
    k0 := prop.PropertyKey.Index(i: 0)
    k1 := prop.PropertyKey.Index(i: 1)

    // Int8
    if ta := MakeTestTypedArray(env, cell.InstanceInt8Array, word.RefIndex(t.Load(&*env.vs, 0)), 0, 4, false) {
        t.Store(mut *env.vs, 1, word.EncodeObjectUnchecked(ta))
        ck.That(SetProperty(env, word.RefIndex(t.Load(&*env.vs, 1)), k0, word.BoxInt32(-5), t.Load(&*env.vs, 1)) == word.True)
        ck.That(GetProperty(env, word.RefIndex(t.Load(&*env.vs, 1)), k0, t.Load(&*env.vs, 1)) == word.BoxInt32(-5))
        ck.That(SetProperty(env, word.RefIndex(t.Load(&*env.vs, 1)), k1, word.BoxInt32(255), t.Load(&*env.vs, 1)) == word.True)
        ck.That(GetProperty(env, word.RefIndex(t.Load(&*env.vs, 1)), k1, t.Load(&*env.vs, 1)) == word.BoxInt32(-1))
    } else {
        ck.That(false)
    }

    // Uint8 & Uint8Clamped (round half-to-even, clamp <0 / >255 / NaN)
    if ta := MakeTestTypedArray(env, cell.InstanceUint8Array, word.RefIndex(t.Load(&*env.vs, 0)), 0, 4, false) {
        t.Store(mut *env.vs, 1, word.EncodeObjectUnchecked(ta))
        ck.That(SetProperty(env, word.RefIndex(t.Load(&*env.vs, 1)), k0, word.BoxInt32(-1), t.Load(&*env.vs, 1)) == word.True)
        ck.That(GetProperty(env, word.RefIndex(t.Load(&*env.vs, 1)), k0, t.Load(&*env.vs, 1)) == word.BoxInt32(255))
    } else {
        ck.That(false)
    }
    if ta := MakeTestTypedArray(env, cell.InstanceUint8ClampedArray, word.RefIndex(t.Load(&*env.vs, 0)), 0, 4, false) {
        t.Store(mut *env.vs, 1, word.EncodeObjectUnchecked(ta))
        idx := word.RefIndex(t.Load(&*env.vs, 1))
        w := t.Load(&*env.vs, 1)
        ck.That(SetProperty(env, idx, k0, word.Box(-10.0), w) == word.True && GetProperty(env, idx, k0, w) == word.BoxInt32(0))
        ck.That(SetProperty(env, idx, k0, word.Box(300.0), w) == word.True && GetProperty(env, idx, k0, w) == word.BoxInt32(255))
        ck.That(SetProperty(env, idx, k0, word.Box(2.5), w) == word.True && GetProperty(env, idx, k0, w) == word.BoxInt32(2))
        ck.That(SetProperty(env, idx, k0, word.Box(3.5), w) == word.True && GetProperty(env, idx, k0, w) == word.BoxInt32(4))
        ck.That(SetProperty(env, idx, k0, word.Box(stdmath.Nan), w) == word.True && GetProperty(env, idx, k0, w) == word.BoxInt32(0))
    } else {
        ck.That(false)
    }

    // Int16 / Uint16 / Int32 / Uint32
    if ta := MakeTestTypedArray(env, cell.InstanceInt16Array, word.RefIndex(t.Load(&*env.vs, 0)), 0, 2, false) {
        w := word.EncodeObjectUnchecked(ta)
        ck.That(SetProperty(env, ta, k0, word.BoxInt32(-32768), w) == word.True && GetProperty(env, ta, k0, w) == word.BoxInt32(-32768))
    } else {
        ck.That(false)
    }
    if ta := MakeTestTypedArray(env, cell.InstanceUint16Array, word.RefIndex(t.Load(&*env.vs, 0)), 0, 2, false) {
        w := word.EncodeObjectUnchecked(ta)
        ck.That(SetProperty(env, ta, k0, word.BoxInt32(-1), w) == word.True && GetProperty(env, ta, k0, w) == word.BoxInt32(65535))
    } else {
        ck.That(false)
    }
    if ta := MakeTestTypedArray(env, cell.InstanceInt32Array, word.RefIndex(t.Load(&*env.vs, 0)), 0, 2, false) {
        w := word.EncodeObjectUnchecked(ta)
        ck.That(SetProperty(env, ta, k0, word.Box(-2147483649.0), w) == word.True && GetProperty(env, ta, k0, w) == word.BoxInt32(2147483647))
    } else {
        ck.That(false)
    }
    if ta := MakeTestTypedArray(env, cell.InstanceUint32Array, word.RefIndex(t.Load(&*env.vs, 0)), 0, 2, false) {
        w := word.EncodeObjectUnchecked(ta)
        ck.That(SetProperty(env, ta, k0, word.BoxInt32(-1), w) == word.True)
        got := GetProperty(env, ta, k0, w)
        ck.That(value.NumberValue(got) == 4294967295.0)
    } else {
        ck.That(false)
    }

    // Float16 / Float32 / Float64
    if ta := MakeTestTypedArray(env, cell.InstanceFloat16Array, word.RefIndex(t.Load(&*env.vs, 0)), 0, 2, false) {
        w := word.EncodeObjectUnchecked(ta)
        ck.That(SetProperty(env, ta, k0, word.Box(1.5), w) == word.True)
        ck.That(value.NumberValue(GetProperty(env, ta, k0, w)) == 1.5)
        ck.That(SetProperty(env, ta, k1, word.Box(70000.0), w) == word.True)
        ck.That(stdmath.IsInf(value.NumberValue(GetProperty(env, ta, k1, w))))
    } else {
        ck.That(false)
    }
    if ta := MakeTestTypedArray(env, cell.InstanceFloat32Array, word.RefIndex(t.Load(&*env.vs, 0)), 0, 2, false) {
        w := word.EncodeObjectUnchecked(ta)
        ck.That(SetProperty(env, ta, k0, word.Box(3.25), w) == word.True && value.NumberValue(GetProperty(env, ta, k0, w)) == 3.25)
    } else {
        ck.That(false)
    }
    if ta := MakeTestTypedArray(env, cell.InstanceFloat64Array, word.RefIndex(t.Load(&*env.vs, 0)), 0, 2, false) {
        w := word.EncodeObjectUnchecked(ta)
        ck.That(SetProperty(env, ta, k0, word.Box(-123.625), w) == word.True && value.NumberValue(GetProperty(env, ta, k0, w)) == -123.625)
    } else {
        ck.That(false)
    }

    // BigInt64 & BigUint64 (plus TypeError on non-BigInt number, string conversion success)
    if ta := MakeTestTypedArray(env, cell.InstanceBigInt64Array, word.RefIndex(t.Load(&*env.vs, 0)), 0, 2, false) {
        t.Store(mut *env.vs, 1, word.EncodeObjectUnchecked(ta))
        b_idx := bigint.NewBigInt(mut HeapOf(mut *env.s), true, [u64(9_000_000_000_000_000_000)][..]) else {
            ck.That(false)
            return
        }
        t.Store(mut *env.vs, 2, word.EncodeBigIntUnchecked(b_idx))
        ck.That(SetProperty(env, word.RefIndex(t.Load(&*env.vs, 1)), k0, t.Load(&*env.vs, 2), t.Load(&*env.vs, 1)) == word.True)
        got := GetProperty(env, word.RefIndex(t.Load(&*env.vs, 1)), k0, t.Load(&*env.vs, 1))
        ck.That(word.IsBigInt(got))
        if word.IsBigInt(got) {
            var h_bi := HeapOf(mut *env.s)
            cl := bigint.CellsOf(&h_bi)
            ck.That(cl.IsNegative(word.RefIndex(got)) && cl.LimbCount(word.RefIndex(got)) == 1 && cl.Limb(word.RefIndex(got), 1, 0) == 9_000_000_000_000_000_000)
        }
        // Setting a Number into BigInt64Array throws TypeError
        ck.That(ThrewTypeError(env, SetProperty(env, word.RefIndex(t.Load(&*env.vs, 1)), k1, word.BoxInt32(5), t.Load(&*env.vs, 1))))
        // Setting string "12345" converts via StringToBigInt -> 12345n
        s12345 := Str(env, "12345") else {
            ck.That(false)
            return
        }
        ck.That(SetProperty(env, word.RefIndex(t.Load(&*env.vs, 1)), k1, s12345, t.Load(&*env.vs, 1)) == word.True)
        got1 := GetProperty(env, word.RefIndex(t.Load(&*env.vs, 1)), k1, t.Load(&*env.vs, 1))
        ck.That(word.IsBigInt(got1) && bigint.CellsOf(&HeapOf(mut *env.s)).Limb(word.RefIndex(got1), 1, 0) == 12345)
    } else {
        ck.That(false)
    }
    if ta := MakeTestTypedArray(env, cell.InstanceBigUint64Array, word.RefIndex(t.Load(&*env.vs, 0)), 0, 2, false) {
        t.Store(mut *env.vs, 1, word.EncodeObjectUnchecked(ta))
        b_idx := bigint.NewBigInt(mut HeapOf(mut *env.s), true, [u64(1)][..]) else {
            ck.That(false)
            return
        }
        t.Store(mut *env.vs, 2, word.EncodeBigIntUnchecked(b_idx))
        ck.That(SetProperty(env, word.RefIndex(t.Load(&*env.vs, 1)), k0, t.Load(&*env.vs, 2), t.Load(&*env.vs, 1)) == word.True)
        got := GetProperty(env, word.RefIndex(t.Load(&*env.vs, 1)), k0, t.Load(&*env.vs, 1))
        ck.That(word.IsBigInt(got))
        if word.IsBigInt(got) {
            var h_bi := HeapOf(mut *env.s)
            cl := bigint.CellsOf(&h_bi)
            ck.That(!cl.IsNegative(word.RefIndex(got)) && cl.Limb(word.RefIndex(got), 1, 0) == 0xFFFF_FFFF_FFFF_FFFF)
        }
    } else {
        ck.That(false)
    }
    ck.That(true)
}

test "TypedArray dispatch handles all 12 kinds including Float16, Uint8Clamped, BigInt64 and BigUint64" (sys: &System) {
    Assert(WithEnv(sys, TypedArrayAllKindsTests).Must())
}

TypedArrayEdgeAndGcTestsIn(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    _ = fx
    buf := MakeTestBuffer(env, 8, 16, true) else {
        ck.That(false)
        return
    }
    bw := word.EncodeObjectUnchecked(buf)
    // AUTO length-tracking Int32Array over resizable buffer (initially 2 elements = 8 bytes)
    ta := MakeTestTypedArray(env, cell.InstanceInt32Array, word.RefIndex(bw), 0, 0, true) else {
        ck.That(false)
        return
    }
    t := ReserveTopWith(env, [bw, word.EncodeObjectUnchecked(ta), word.Undefined][..]) else {
        ck.That(false)
        return
    }
    defer Release(env, t)
    // Put index `5` on Object.prototype to ensure OOB / invalid canonical numeric index NEVER falls through!
    op := env.realm.GetIntrinsic(realm.IntrinsicId.ObjectProto)
    ck.That(GenericDefineKeyed(env, op, word.BoxInt32(5), word.BoxInt32(999)) != word.Exc)

    k0 := prop.PropertyKey.Index(i: 0)
    k5 := prop.PropertyKey.Index(i: 5)
    k_neg1 := TestPropKey(env, "-1") else {
        ck.That(false)
        return
    }
    k_neg0 := TestPropKey(env, "-0") else {
        ck.That(false)
        return
    }

    ta_idx := word.RefIndex(t.Load(&*env.vs, 1))
    ta_w := t.Load(&*env.vs, 1)
    ck.That(SetProperty(env, ta_idx, k0, word.BoxInt32(10), ta_w) == word.True)
    ck.That(ObjectHasProperty(env, ta_idx, k0) == word.True)
    ck.That(ObjectHasProperty(env, ta_idx, k5) == word.False)
    ck.That(ObjectHasProperty(env, ta_idx, k_neg1) == word.False)
    ck.That(ObjectHasProperty(env, ta_idx, k_neg0) == word.False)
    ck.That(GetProperty(env, ta_idx, k5, ta_w) == word.Undefined)
    ck.That(GetProperty(env, ta_idx, k_neg1, ta_w) == word.Undefined)

    // DeleteProperty: false for valid element, true for invalid/OOB canonical index
    ck.That(DeleteProperty(env, ta_idx, k0) == word.False)
    ck.That(DeleteProperty(env, ta_idx, k5) == word.True)
    ck.That(DeleteProperty(env, ta_idx, k_neg1) == word.True)

    // Receiver != O: valid index defines on receiver, invalid index succeeds without defining on receiver
    rcvr_obj := NewObj(env) else {
        ck.That(false)
        return
    }
    rcvr_w := word.EncodeObjectUnchecked(rcvr_obj)
    ck.That(SetProperty(env, ta_idx, k0, word.BoxInt32(77), rcvr_w) == word.True)
    ck.That(GetProperty(env, rcvr_obj, k0, rcvr_w) == word.BoxInt32(77))
    ck.That(GetProperty(env, ta_idx, k0, ta_w) == word.BoxInt32(10))
    ck.That(SetProperty(env, ta_idx, k5, word.BoxInt32(88), rcvr_w) == word.True)
    ck.That(GetOwnPropertyStatus(env, rcvr_obj, k5).outcome == ProxyOwnOutcome.Absent)

    // DefineOwnProperty: true for valid mutable data desc, false for non-configurable / non-writable / OOB
    ck.That(true)
}

TypedArrayEdgePartB(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    buf := MakeTestBuffer(env, 8, 16, true) else {
        ck.That(false)
        return
    }
    bw := word.EncodeObjectUnchecked(buf)
    ta := MakeTestTypedArray(env, cell.InstanceInt32Array, word.RefIndex(bw), 0, 0, true) else {
        ck.That(false)
        return
    }
    t := ReserveTopWith(env, [bw, word.EncodeObjectUnchecked(ta)][..]) else {
        ck.That(false)
        return
    }
    defer Release(env, t)
    k0 := prop.PropertyKey.Index(i: 0)
    k1 := prop.PropertyKey.Index(i: 1)
    k5 := prop.PropertyKey.Index(i: 5)
    k_foo := TestPropKey(env, "foo") else {
        ck.That(false)
        return
    }
    ta_idx := word.RefIndex(t.Load(&*env.vs, 1))
    ta_w := t.Load(&*env.vs, 1)

    d_bad := DataDescriptor(word.BoxInt32(1), shape.AttrEnumerable)
    ck.That(DefineOwnProperty(env, ta_idx, k0, &d_bad) == word.False)
    d_oob := DataDescriptor(word.BoxInt32(1), shape.AttrDefaultData)
    ck.That(DefineOwnProperty(env, ta_idx, k5, &d_oob) == word.False)
    d_ok := DataDescriptor(word.BoxInt32(22), shape.AttrDefaultData)
    ck.That(DefineOwnProperty(env, ta_idx, k1, &d_ok) == word.True)
    ck.That(GetProperty(env, ta_idx, k1, ta_w) == word.BoxInt32(22))

    // Named non-canonical property still lives as ordinary property + OwnPropertyKeys order
    ck.That(SetProperty(env, ta_idx, k_foo, word.BoxInt32(7), ta_w) == word.True)
    var idxs := List[u32].New(fx.a)
    var names := List[word.Value].New(fx.a)
    ck.That(OwnPropertyKeysStatus(env, ta_idx, mut idxs, mut names) == word.Undefined)
    ck.That(idxs.Len() == 2 && idxs.Items()[0] == 0 && idxs.Items()[1] == 1 && names.Len() == 1)

    // Shrink resizable buffer to 4 bytes -> index 1 becomes OOB! Grow back to 8 bytes -> index 1 is in bounds again!
    TestSetBufferLength(env, word.RefIndex(t.Load(&*env.vs, 0)), 4, false)
    ck.That(ObjectHasProperty(env, ta_idx, k1) == word.False)
    ck.That(GetProperty(env, ta_idx, k1, ta_w) == word.Undefined)
    TestSetBufferLength(env, word.RefIndex(t.Load(&*env.vs, 0)), 8, false)
    ck.That(ObjectHasProperty(env, ta_idx, k1) == word.True)
    ck.That(GetProperty(env, ta_idx, k1, ta_w) == word.BoxInt32(22))
    ck.That(true)
}

test "TypedArray dispatch handles OOB/proto isolation, Delete and Receiver != O" (sys: &System) {
    Assert(WithEnv(sys, TypedArrayEdgeAndGcTestsIn).Must())
}

test "TypedArray dispatch handles DefineOwnProperty, named OwnPropertyKeys and AUTO resize" (sys: &System) {
    Assert(WithEnv(sys, TypedArrayEdgePartB).Must())
}

TypedArrayGcDetachTests(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    _ = fx
    fns := TaValueOfNatives
    natives := RegisterNatives(mut *env.code, fns[..]) else {
        ck.That(false)
        return
    }
    var tenv := Env(
        s: mut *env.s,
        pk: env.pk,
        cycle: mut *env.cycle,
        ss: env.ss,
        agent: env.agent,
        atoms: env.atoms,
        realm: mut *env.realm,
        names: env.names,
        call: Call,
        vs: mut *env.vs,
        code: mut *env.code,
        ray: none,
        tier: none,
        first_glint_budget: none,
        natives: natives,
        out: mut *env.out,
        script: none,
        scratch: env.scratch,
        jobs: mut *env.jobs,
        trusted_rem: mut *env.trusted_rem,
        types: env.types,
        after_collect: none,
        proxy: none,
        clock: none,
        symbol_reg: none,
        hash_gen: none,
        pinned_syms: none,
        random_state: RandomState.Default(),
        global_object: word.Undefined,
        root_scope: none,
        interrupt_hooks: env.interrupt_hooks,
        host_event_loop: none,
        module_hooks: none,
    )
    tenv.s.nursery.Attach(tenv.s.c, mut *tenv.s.agent_cx)
    TypedArrayGcDetachTestsIn(mut tenv, ck)
}

TypedArrayGcDetachTestsIn(env: mut Env, ck: mut string.Checks) {
    buf := MakeTestBuffer(env, 8, 16, true) else {
        ck.That(false)
        return
    }
    bw := word.EncodeObjectUnchecked(buf)
    ta := MakeTestTypedArray(env, cell.InstanceInt32Array, word.RefIndex(bw), 0, 0, true) else {
        ck.That(false)
        return
    }
    t := ReserveTopWith(env, [bw, word.EncodeObjectUnchecked(ta), word.Undefined][..]) else {
        ck.That(false)
        return
    }
    defer Release(env, t)
    k0 := prop.PropertyKey.Index(i: 0)

    // CS38 moving-GC during valueOf in TypedArraySetElement
    obj_gc := NewObj(env) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 2, word.EncodeObjectUnchecked(obj_gc))
    vo_atom := Atom(env, "valueOf") else {
        ck.That(false)
        return
    }
    ck.That(GenericDefineNamed(env, t.Load(&*env.vs, 2), vo_atom, Builtin(env, 0, false)) != word.Exc)
    before_gc := CollectionCount(&*env)
    ck.That(SetProperty(env, word.RefIndex(t.Load(&*env.vs, 1)), k0, t.Load(&*env.vs, 2), t.Load(&*env.vs, 1)) == word.True)
    ck.That(CollectionCount(&*env) > before_gc)
    ck.That(GetProperty(env, word.RefIndex(t.Load(&*env.vs, 1)), k0, t.Load(&*env.vs, 1)) == word.BoxInt32(42))

    // valueOf detaches buffer mid-SetProperty -> witness re-check skips write cleanly and returns true
    obj_det := NewObj(env) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 2, word.EncodeObjectUnchecked(obj_det))
    ck.That(GenericDefineNamed(env, t.Load(&*env.vs, 2), vo_atom, Builtin(env, 1, false)) != word.Exc)
    env.s.agent_cx.pending = t.Load(&*env.vs, 0)
    ck.That(SetProperty(env, word.RefIndex(t.Load(&*env.vs, 1)), k0, t.Load(&*env.vs, 2), t.Load(&*env.vs, 1)) == word.True)
    ck.That(GetProperty(env, word.RefIndex(t.Load(&*env.vs, 1)), k0, t.Load(&*env.vs, 1)) == word.Undefined)
    ck.That(ObjectHasProperty(env, word.RefIndex(t.Load(&*env.vs, 1)), k0) == word.False)

    // Prototype walk onto TypedArray: receiver == next must still run TypedArraySetElement conversion (10.1.9.2 + 10.4.5.5 1.b.i)
    buf2 := MakeTestBuffer(env, 8, 8, false) else {
        ck.That(false)
        return
    }
    ta2 := MakeTestTypedArray(env, cell.InstanceInt32Array, buf2, 0, 2, false) else {
        ck.That(false)
        return
    }
    sub := NewObj(env) else {
        ck.That(false)
        return
    }
    obj_throw := NewObj(env) else {
        ck.That(false)
        return
    }
    t2 := ReserveTopWith(env, [word.EncodeObjectUnchecked(ta2), word.EncodeObjectUnchecked(sub), word.EncodeObjectUnchecked(obj_throw)][..]) else {
        ck.That(false)
        return
    }
    defer Release(env, t2)
    ck.That(GenericDefineNamed(env, t2.Load(&*env.vs, 2), vo_atom, Builtin(env, 2, false)) != word.Exc)
    ck.That(SetPrototypeOf(env, word.RefIndex(t2.Load(&*env.vs, 1)), t2.Load(&*env.vs, 0)) == word.True)
    k5 := prop.PropertyKey.Index(i: 5)
    k_neg0 := TestPropKey(env, "-0") else {
        ck.That(false)
        return
    }
    // receiver == sub (not ta2) + OOB index -> returns true WITHOUT running valueOf
    ck.That(SetProperty(env, word.RefIndex(t2.Load(&*env.vs, 1)), k5, t2.Load(&*env.vs, 2), t2.Load(&*env.vs, 1)) == word.True)
    // receiver == ta2 + OOB index or "-0" -> runs TypedArraySetElement -> valueOf throws TypeError
    ck.That(ThrewTypeError(env, SetProperty(env, word.RefIndex(t2.Load(&*env.vs, 1)), k5, t2.Load(&*env.vs, 2), t2.Load(&*env.vs, 0))))
    ck.That(ThrewTypeError(env, SetProperty(env, word.RefIndex(t2.Load(&*env.vs, 1)), k_neg0, t2.Load(&*env.vs, 2), t2.Load(&*env.vs, 0))))
    // receiver == sub + valid index 0 -> creates ordinary property on sub without mutating ta2
    ck.That(SetProperty(env, word.RefIndex(t2.Load(&*env.vs, 1)), k0, word.BoxInt32(91), t2.Load(&*env.vs, 1)) == word.True)
    ck.That(GetProperty(env, word.RefIndex(t2.Load(&*env.vs, 1)), k0, t2.Load(&*env.vs, 1)) == word.BoxInt32(91))
    ck.That(GetProperty(env, word.RefIndex(t2.Load(&*env.vs, 0)), k0, t2.Load(&*env.vs, 0)) == word.BoxInt32(0))
    ck.That(true)
}

test "TypedArray dispatch survives moving GC in valueOf and mid-set detach" (sys: &System) {
    Assert(WithEnv(sys, TypedArrayGcDetachTests).Must())
}

// ============================================================================
// 2. ProxyHooks dispatch tests (all 13 internal methods + cycles + bound + GC)
// ============================================================================

MakeTestProxy(env: mut Env, target: word.Value, handler: word.Value, callable_ctor: bool): ?u32 {
    t := ReserveTopWith(env, [target, handler][..]) else {
        return none
    }
    defer Release(env, t)
    flags: u16 = if callable_ctor { shape.ShapeFlagCallable | shape.ShapeFlagConstructor } else { 0 }
    sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceProxy, realm.ProtoNull, 0, 2, env.realm.Subspace(), 0)) else {
        return none
    }
    // Note: MakeRootShapeKey sets constructor flags for constructor Proxies when requested via flags param on internal shapes.
    _ = flags
    rec := env.ss.GetShape(sid)
    var h := HeapOf(mut *env.s)
    o := closure.NewObjectCell(mut h, sid, &rec, elements.KindPackedInt32, closure.NoSlots[..]) else {
        return none
    }
    if !h.InitValue(o.idx, o.size, 16, t.Load(&*env.vs, 0)) || !h.InitValue(o.idx, o.size, 24, t.Load(&*env.vs, 1)) {
        return none
    }
    return some(o.idx)
}

MakeCtorProxy(env: mut Env, target: word.Value, handler: word.Value): ?u32 {
    t := ReserveTopWith(env, [target, handler][..]) else {
        return none
    }
    defer Release(env, t)
    var k := shape.MakeRootShapeKey(cell.InstanceProxy, realm.ProtoNull, 0, 2, env.realm.Subspace(), 0)
    k.target_constructs = true
    sid := env.ss.GetOrCreateRootShape(none, k) else {
        return none
    }
    rec := env.ss.GetShape(sid)
    var h := HeapOf(mut *env.s)
    o := closure.NewObjectCell(mut h, sid, &rec, elements.KindPackedInt32, closure.NoSlots[..]) else {
        return none
    }
    if !h.InitValue(o.idx, o.size, 16, t.Load(&*env.vs, 0)) || !h.InitValue(o.idx, o.size, 24, t.Load(&*env.vs, 1)) {
        return none
    }
    return some(o.idx)
}

MockProxyGetProto(env: mut Env, proxy: word.Value): word.Value {
    _ = env
    _ = proxy
    return word.BoxInt32(1001)
}
MockProxySetProto(env: mut Env, proxy: word.Value, v: word.Value): word.Value {
    _ = env
    _ = proxy
    _ = v
    return word.True
}
MockProxyIsExtensible(env: mut Env, proxy: word.Value): word.Value {
    _ = env
    _ = proxy
    return word.False
}
MockProxyPreventExt(env: mut Env, proxy: word.Value): word.Value {
    _ = env
    _ = proxy
    return word.True
}
MockProxyGetOwnProp(env: mut Env, proxy: word.Value, key: prop.PropertyKey): ProxyOwnProp {
    _ = proxy
    match key {
        .Index(i) {
            if i == 7 {
                return ProxyOwnProp(outcome: ProxyOwnOutcome.Found, desc: DataDescriptor(word.BoxInt32(70), shape.AttrDefaultData))
            }
            return ProxyOwnProp(outcome: ProxyOwnOutcome.Absent, desc: EmptyProxyDesc)
        }
        .Named(k) {
            if k.word == AtomWord(env.names.length) {
                return ProxyOwnProp(outcome: ProxyOwnOutcome.Found, desc: DataDescriptor(word.BoxInt32(3), shape.AttrEnumerable))
            }
            return ProxyOwnProp(outcome: ProxyOwnOutcome.Absent, desc: EmptyProxyDesc)
        }
    }
}
MockProxyDefineOwnProp(env: mut Env, proxy: word.Value, key: prop.PropertyKey, desc: &PropertyDescriptor): word.Value {
    _ = proxy
    _ = key
    env.s.agent_cx.pending = desc.value
    return word.True
}
MockProxyHasProp(env: mut Env, proxy: word.Value, key: prop.PropertyKey): word.Value {
    _ = env
    _ = proxy
    _ = key
    return word.True
}
MockProxyGet(env: mut Env, proxy: word.Value, key: prop.PropertyKey, receiver: word.Value): word.Value {
    _ = env
    _ = proxy
    _ = key
    return receiver
}
MockProxySet(env: mut Env, proxy: word.Value, key: prop.PropertyKey, v: word.Value, receiver: word.Value): word.Value {
    _ = proxy
    _ = key
    _ = receiver
    env.s.agent_cx.pending = v
    return word.True
}
MockProxyDelete(env: mut Env, proxy: word.Value, key: prop.PropertyKey): word.Value {
    _ = env
    _ = proxy
    _ = key
    return word.False
}
MockProxyNonArrayOwnKeys(env: mut Env, proxy: word.Value): word.Value {
    _ = proxy
    obj := NewObj(env) else {
        return word.Exc
    }
    return word.EncodeObjectUnchecked(obj)
}

MockProxyOwnKeys(env: mut Env, proxy: word.Value): word.Value {
    _ = proxy
    arr := NewArrayIn(env)
    if word.IsSentinel(arr) {
        return arr
    }
    t := ReserveTopWith(env, [arr][..]) else {
        return word.Exc
    }
    defer Release(env, t)
    s0 := Str(env, "0") else {
        return word.Exc
    }
    _ = SetProperty(env, word.RefIndex(t.Load(&*env.vs, 0)), prop.PropertyKey.Index(i: 0), s0, t.Load(&*env.vs, 0))
    _ = SetProperty(env, word.RefIndex(t.Load(&*env.vs, 0)), prop.PropertyKey.Index(i: 1), AtomWord(env.names.length), t.Load(&*env.vs, 0))
    return t.Load(&*env.vs, 0)
}
MockProxyCall(env: mut Env, proxy: word.Value, this: word.Value, args: []word.Value): word.Value {
    _ = env
    _ = proxy
    var sum: i32 = if word.IsInt32(this) { word.UnboxInt32(this) } else { 0 }
    for a in args {
        if word.IsInt32(a) {
            sum += word.UnboxInt32(a)
        }
    }
    return word.BoxInt32(sum)
}
MockProxyConstruct(env: mut Env, proxy: word.Value, args: []word.Value, new_target: word.Value): word.Value {
    _ = env
    _ = proxy
    _ = new_target
    return word.BoxInt32(Cast[i32](args.Len()))
}

const TestMockProxyHooks: ProxyHooks = ProxyHooks(
    get_prototype_of: MockProxyGetProto,
    set_prototype_of: MockProxySetProto,
    is_extensible: MockProxyIsExtensible,
    prevent_extensions: MockProxyPreventExt,
    get_own_property: MockProxyGetOwnProp,
    define_own_property: MockProxyDefineOwnProp,
    has_property: MockProxyHasProp,
    get: MockProxyGet,
    set: MockProxySet,
    delete_property: MockProxyDelete,
    own_property_keys: MockProxyOwnKeys,
    call: MockProxyCall,
    construct: MockProxyConstruct,
)

ProxyHooksDispatchTests(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    tgt := NewObj(env) else {
        ck.That(false)
        return
    }
    hdl := NewObj(env) else {
        ck.That(false)
        return
    }
    // 1. env.proxy == none fails with InternalIn
    p0 := MakeTestProxy(env, word.EncodeObjectUnchecked(tgt), word.EncodeObjectUnchecked(hdl), false) else {
        ck.That(false)
        return
    }
    pw := word.EncodeObjectUnchecked(p0)
    fn_tgt := Builtin(env, 0, false)
    p_nonctor := MakeTestProxy(env, fn_tgt, word.EncodeObjectUnchecked(hdl), false) else {
        ck.That(false)
        return
    }
    p_ctor := MakeCtorProxy(env, Builtin(env, 0, true), word.EncodeObjectUnchecked(hdl)) else {
        ck.That(false)
        return
    }
    t := ReserveTopWith(env, [pw, word.EncodeObjectUnchecked(p_nonctor), word.EncodeObjectUnchecked(p_ctor), word.Undefined][..]) else {
        ck.That(false)
        return
    }
    defer Release(env, t)
    k_len := prop.AtomPropertyKey(env.s.Cells(), env.names.length)
    k7 := prop.PropertyKey.Index(i: 7)

    p_idx := word.RefIndex(t.Load(&*env.vs, 0))
    ck.That(GetPrototypeOf(env, p_idx) == word.Exc)
    ck.That(SetPrototypeOf(env, p_idx, word.Null) == word.Exc)
    ck.That(IsExtensible(env, p_idx) == word.Exc)
    ck.That(PreventExtensions(env, p_idx) == word.Exc)
    ck.That(GetOwnPropertyStatus(env, p_idx, k_len).outcome == ProxyOwnOutcome.Exc)
    d0 := DataDescriptor(word.BoxInt32(9), shape.AttrDefaultData)
    ck.That(DefineOwnProperty(env, p_idx, k_len, &d0) == word.Exc)
    ck.That(ObjectHasProperty(env, p_idx, k_len) == word.Exc)
    ck.That(GetProperty(env, p_idx, k_len, word.Undefined) == word.Exc)
    ck.That(SetProperty(env, p_idx, k_len, word.BoxInt32(9), word.Undefined) == word.Exc)
    ck.That(DeleteProperty(env, p_idx, k_len) == word.Exc)
    var idxs0 := List[u32].New(fx.a)
    var names0 := List[word.Value].New(fx.a)
    ck.That(OwnPropertyKeysStatus(env, p_idx, mut idxs0, mut names0) == word.Exc)
    env.s.agent_cx.pending = word.Undefined
    var own_keys_failed := false
    OwnPropertyKeys(env, p_idx, mut idxs0, mut names0) else {
        own_keys_failed = true
    }
    ck.That(own_keys_failed)
    env.s.agent_cx.pending = word.Undefined
    ck.That(Call0(env, t.Load(&*env.vs, 1), word.Undefined) == word.Exc)
    ck.That(Construct(env, t.Load(&*env.vs, 2), [word.BoxInt32(1)][..], t.Load(&*env.vs, 2)) == word.Exc)

    // 2. Install TestMockProxyHooks and test all 13 internal methods + non-ctor IsCallable + Bound chain + cycle stop
    env.proxy = some(TestMockProxyHooks)
    ck.That(GetPrototypeOf(env, p_idx) == word.BoxInt32(1001))
    ck.That(SetPrototypeOf(env, p_idx, word.Null) == word.True)
    ck.That(IsExtensible(env, p_idx) == word.False && !ObjectIsExtensible(env, p_idx))
    ck.That(PreventExtensions(env, p_idx) == word.True)

    got_desc := GetOwnPropertyStatus(env, p_idx, k7)
    ck.That(got_desc.outcome == ProxyOwnOutcome.Found && got_desc.desc.value == word.BoxInt32(70))
    ck.That(DefineOwnProperty(env, p_idx, k7, &d0) == word.True && env.s.agent_cx.pending == word.BoxInt32(9))
    env.s.agent_cx.pending = word.Undefined
    ck.That(ObjectHasProperty(env, p_idx, k_len) == word.True)
    rcvr := word.BoxInt32(55)
    ck.That(GetProperty(env, p_idx, k_len, rcvr) == rcvr)
    ck.That(SetProperty(env, p_idx, k_len, word.BoxInt32(88), word.Undefined) == word.True && env.s.agent_cx.pending == word.BoxInt32(88))
    env.s.agent_cx.pending = word.Undefined
    ck.That(DeleteProperty(env, p_idx, k_len) == word.False)

    var idxs1 := List[u32].New(fx.a)
    var names1 := List[word.Value].New(fx.a)
    ck.That(OwnPropertyKeysStatus(env, p_idx, mut idxs1, mut names1) == word.Undefined)
    ck.That(idxs1.Len() == 1 && idxs1.Items()[0] == 0 && names1.Len() == 1 && names1.Items()[0] == AtomWord(env.names.length))

    // Non-constructor callable Proxy: IsCallable true, IsConstructor false, Call works, Construct throws TypeError
    nc_w := t.Load(&*env.vs, 1)
    c_w := t.Load(&*env.vs, 2)
    ck.That(IsCallable(env, nc_w) && !IsConstructor(env, nc_w))
    ck.That(IsCallable(env, c_w) && IsConstructor(env, c_w))
    ck.That(Call(env, nc_w, word.BoxInt32(10), [word.BoxInt32(20), word.BoxInt32(30)][..]) == word.BoxInt32(60))
    ck.That(ThrewTypeError(env, Construct(env, nc_w, [word.BoxInt32(1)][..], nc_w)))
    ck.That(Construct(env, c_w, [word.BoxInt32(1), word.BoxInt32(2)][..], c_w) == word.BoxInt32(2))

    // Bound function over Proxy: gathers bound args + call args
    bf_sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceBoundFunction, realm.ProtoNull, 0, 3, env.realm.Subspace(), 0)) else {
        ck.That(false)
        return
    }
    var h2 := HeapOf(mut *env.s)
    bf_rec := env.ss.GetShape(bf_sid)
    bf_idx := exotic.BoundFunctionCreate(mut h2, bf_sid, &bf_rec, t.Load(&*env.vs, 1), word.BoxInt32(5), [word.BoxInt32(6), word.BoxInt32(7)][..]) else {
        ck.That(false)
        return
    }
    bf_w := word.EncodeObjectUnchecked(bf_idx)
    ck.That(Call(env, bf_w, word.BoxInt32(999), [word.BoxInt32(8)][..]) == word.BoxInt32(26))

    // SetPrototypeOf step 7.c.i cycle walk stops at Proxy (plain -> proxy; proxy's shape proto is null, wait: set plain's proto to proxy, no cycle even if target had cycles)
    plain := NewObj(env) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 3, word.EncodeObjectUnchecked(plain))
    // Make plain -> p_idx succeed cleanly (stops at Proxy during prototype cycle check)
    ck.That(SetPrototypeOf(env, word.RefIndex(t.Load(&*env.vs, 3)), t.Load(&*env.vs, 0)) == word.True)
    // Receiver is a Proxy in SetOnReceiver (OrdinarySet on plain proto chain)
    sub_plain := NewObj(env) else {
        ck.That(false)
        return
    }
    ck.That(SetProperty(env, sub_plain, k7, word.BoxInt32(123), t.Load(&*env.vs, 0)) == word.True)
    ck.That(env.s.agent_cx.pending == word.BoxInt32(123))
    env.s.agent_cx.pending = word.Undefined

    // ProxyOwnKeysInto rejects a non-Array return object cleanly (G1)
    var bad_hooks := TestMockProxyHooks
    bad_hooks.own_property_keys = MockProxyNonArrayOwnKeys
    env.proxy = some(bad_hooks)
    var idxs_bad := List[u32].New(fx.a)
    var names_bad := List[word.Value].New(fx.a)
    ck.That(OwnPropertyKeysStatus(env, word.RefIndex(t.Load(&*env.vs, 0)), mut idxs_bad, mut names_bad) == word.Exc)
    env.s.agent_cx.pending = word.Undefined
}

test "ProxyHooks dispatch covers all 13 traps, none->Internal, callable non-ctor, bound proxy and cycle stop" (sys: &System) {
    Assert(WithEnv(sys, ProxyHooksDispatchTests).Must())
}

// ============================================================================
// 3. RT1b Iterator protocol tests
// ============================================================================

IterTestSymFn(env: mut Env, fp: u64): word.Value {
    env.s.agent_cx.collect_due = 1
    Safepoint(env)
    t := Reserve(env, fp, 1, 1) else {
        return word.Exc
    }
    defer Release(env, t)
    t.Store(mut *env.vs, 0, ThisArg(&*env, fp))
    k_it := Atom(env, "iter") else {
        return word.Exc
    }
    return GenericGetNamed(env, t.Load(&*env.vs, 0), k_it)
}

IterTestNextFn(env: mut Env, fp: u64): word.Value {
    env.s.agent_cx.collect_due = 1
    Safepoint(env)
    t := Reserve(env, fp, 1, 2) else {
        return word.Exc
    }
    defer Release(env, t)
    t.Store(mut *env.vs, 0, ThisArg(&*env, fp))
    k_step := Atom(env, "step") else {
        return word.Exc
    }
    st := GenericGetNamed(env, t.Load(&*env.vs, 0), k_step)
    step := if word.IsInt32(st) { word.UnboxInt32(st) } else { 0 }
    _ = GenericDefineNamed(env, t.Load(&*env.vs, 0), k_step, word.BoxInt32(step + 1))

    res := NewObj(env) else {
        return word.Exc
    }
    t.Store(mut *env.vs, 1, word.EncodeObjectUnchecked(res))
    k_done := Atom(env, "done") else {
        return word.Exc
    }
    k_val := Atom(env, "value") else {
        return word.Exc
    }
    if step >= 2 {
        _ = GenericDefineNamed(env, t.Load(&*env.vs, 1), k_done, word.True)
        _ = GenericDefineNamed(env, t.Load(&*env.vs, 1), k_val, word.Undefined)
    } else {
        _ = GenericDefineNamed(env, t.Load(&*env.vs, 1), k_done, word.False)
        _ = GenericDefineNamed(env, t.Load(&*env.vs, 1), k_val, word.BoxInt32((step + 1) * 10))
    }
    return t.Load(&*env.vs, 1)
}

IterTestRetFn(env: mut Env, fp: u64): word.Value {
    env.s.agent_cx.collect_due = 1
    Safepoint(env)
    t := Reserve(env, fp, 1, 1) else {
        return word.Exc
    }
    defer Release(env, t)
    t.Store(mut *env.vs, 0, ThisArg(&*env, fp))
    k_closed := Atom(env, "closed") else {
        return word.Exc
    }
    _ = GenericDefineNamed(env, t.Load(&*env.vs, 0), k_closed, word.True)
    k_throw := Atom(env, "return_throws") else {
        return word.Exc
    }
    if GenericGetNamed(env, t.Load(&*env.vs, 0), k_throw) == word.True {
        return ThrowIn(env, ErrorKind.RangeError, "return threw")
    }
    res := NewObj(env) else {
        return word.Exc
    }
    return word.EncodeObjectUnchecked(res)
}

const IterTestNatives: [3]NativeFn = [IterTestSymFn, IterTestNextFn, IterTestRetFn]

IteratorProtocolTests(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    fns := IterTestNatives
    natives := RegisterNatives(mut *env.code, fns[..]) else {
        ck.That(false)
        return
    }
    var ienv := Env(
        s: mut *env.s,
        pk: env.pk,
        cycle: mut *env.cycle,
        ss: env.ss,
        agent: env.agent,
        atoms: env.atoms,
        realm: mut *env.realm,
        names: env.names,
        call: Call,
        vs: mut *env.vs,
        code: mut *env.code,
        ray: none,
        tier: none,
        first_glint_budget: none,
        natives: natives,
        out: mut *env.out,
        script: none,
        scratch: env.scratch,
        jobs: mut *env.jobs,
        trusted_rem: mut *env.trusted_rem,
        types: env.types,
        after_collect: none,
        proxy: none,
        clock: none,
        symbol_reg: none,
        hash_gen: none,
        pinned_syms: none,
        random_state: RandomState.Default(),
        global_object: word.Undefined,
        root_scope: none,
        interrupt_hooks: env.interrupt_hooks,
        host_event_loop: none,
        module_hooks: none,
    )
    ienv.s.nursery.Attach(ienv.s.c, mut *ienv.s.agent_cx)
    IteratorProtocolTestsIn(mut ienv, fx, ck)
}

IteratorProtocolTestsIn(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    // 1. names.iterator == 0 throws TypeError
    t := ReserveTop(env, 8) else {
        ck.That(false)
        return
    }
    defer Release(env, t)
    plain := NewObj(env) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 0, word.EncodeObjectUnchecked(plain))
    ck.That(ThrewTypeError(env, GetIterator(env, &t, 0, 1, 2, 3)))

    // Install @@iterator symbol on env.names
    wk := symbol.NewWellKnownSymbols(mut *env.s, env.atoms, fx.hasher) else {
        ck.That(false)
        return
    }
    env.names.iterator = wk.Get(symbol.WellKnownId.Iterator)

    // 2. Missing / non-callable [Symbol.iterator] throws TypeError
    ck.That(ThrewTypeError(env, GetIterator(env, &t, 0, 1, 2, 3)))
    sym_w := word.EncodeSymbolUnchecked(env.names.iterator)
    ck.That(GenericDefineKeyed(env, t.Load(&*env.vs, 0), sym_w, word.BoxInt32(99)) != word.Exc)
    ck.That(ThrewTypeError(env, GetIterator(env, &t, 0, 1, 2, 3)))

    // 3. Valid iterable with moving GC on Symbol.iterator, next(), return()
    it_obj := NewObj(env) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 4, word.EncodeObjectUnchecked(it_obj))
    k_next := Atom(env, "next") else {
        ck.That(false)
        return
    }
    k_ret := Atom(env, "return") else {
        ck.That(false)
        return
    }
    k_iter := Atom(env, "iter") else {
        ck.That(false)
        return
    }
    k_closed := Atom(env, "closed") else {
        ck.That(false)
        return
    }
    k_throw := Atom(env, "return_throws") else {
        ck.That(false)
        return
    }
    ck.That(GenericDefineNamed(env, t.Load(&*env.vs, 4), k_next, Builtin(env, 1, false)) != word.Exc)
    ck.That(GenericDefineNamed(env, t.Load(&*env.vs, 4), k_ret, Builtin(env, 2, false)) != word.Exc)
    ck.That(GenericDefineNamed(env, t.Load(&*env.vs, 0), k_iter, t.Load(&*env.vs, 4)) != word.Exc)
    ck.That(GenericDefineKeyed(env, t.Load(&*env.vs, 0), sym_w, Builtin(env, 0, false)) != word.Exc)

    ck.That(GetIterator(env, &t, 0, 1, 2, 3) == word.Undefined)
    s1 := IteratorStepValue(env, &t, 1, 2, 5, 3)
    ck.That(s1 != IterStep.Term)
    ck.That(s1 != IterStep.Throw)
    ck.That(s1 != IterStep.Done)
    ck.That(t.Load(&*env.vs, 5) == word.BoxInt32(10))
    ck.That(IteratorStepValue(env, &t, 1, 2, 5, 3) == IterStep.Value && t.Load(&*env.vs, 5) == word.BoxInt32(20))
    ck.That(IteratorStepValue(env, &t, 1, 2, 5, 3) == IterStep.Done)

    // 4. Normal IteratorClose calls .return() and preserves normal_val
    closed := IteratorClose(env, &t, 1, 6, 3, false, word.BoxInt32(777))
    ck.That(closed == word.BoxInt32(777))
    ck.That(GenericGetNamed(env, t.Load(&*env.vs, 1), k_closed) == word.True)

    // 5. IfAbruptCloseIterator preserves original TypeError even if .return() throws RangeError
    ck.That(GenericDefineNamed(env, t.Load(&*env.vs, 1), k_throw, word.True) != word.Exc)
    orig := ThrowIn(env, ErrorKind.TypeError, "original loop throw")
    res_abrupt := IfAbruptCloseIterator(env, &t, 1, 6, 3, orig)
    ck.That(ThrewTypeError(env, res_abrupt))

    // 6. TermPending terminates GetIterator cleanly
    RaiseTermForTest(&*env)
    ck.That(GetIterator(env, &t, 0, 1, 2, 3) == word.Term)
}

test "RT1b Iterator protocol handles GetIterator, IteratorStepValue, IteratorClose and moving GC" (sys: &System) {
    Assert(WithEnv(sys, IteratorProtocolTests).Must())
}
