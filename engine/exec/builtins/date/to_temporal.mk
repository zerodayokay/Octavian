// Why: Implements `Date.prototype.toTemporalInstant` converting `[[DateValue]]` milliseconds to exact nanosecond `Temporal.Instant` objects.
// What: `DateProtoToTemporalInstant`.
// How: Multiplies finite integral time values by `10^6` in exact 128-bit arithmetic (`num.I128`) and allocates a `Temporal.Instant` cell rooted with `runtime.Temps`.

import builtins.bigint
import oct_base.num
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.realm
import oct_object.shape
import runtime
import std.math

const InstantInstanceType: u16 = cell.InstanceGenerator
const InstantCellBytes: u64 = 40
const OffInstantTag: u64 = 16
const OffInstantNsVal: u64 = 24
const OffInstantRef: u64 = 32
const OffInstantAux32: u64 = 36
const MagicTemporalInstant: u64 = 0x4C58_5449_0000_0001
const NsPerMs: i64 = 1_000_000

DateInstantBigInt(env: mut runtime.Env, ns: num.I128): word.Value {
    if ns.IsZero() {
        return bigint.ZeroBigInt(env)
    }
    neg := ns.IsNeg()
    mag := ns.Abs() else {
        limbs_min: [2]u64 = [0, 0x8000_0000_0000_0000]
        return bigint.NewBigIntWord(env, true, limbs_min[..])
    }
    if mag.hi == 0 {
        limbs1: [1]u64 = [mag.lo]
        return bigint.NewBigIntWord(env, neg, limbs1[..])
    }
    limbs2: [2]u64 = [mag.lo, Trunc[u64](mag.hi)]
    return bigint.NewBigIntWord(env, neg, limbs2[..])
}

// Temporal 14.1.1 Date.prototype.toTemporalInstant (sec-date.prototype.totemporalinstant)
/// `date.toTemporalInstant()`: converts finite `[[DateValue]]` (ms) into `Temporal.Instant` (`ms * 10^6` ns), throwing `RangeError` for `NaN`.
export DateProtoToTemporalInstant(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Let dateObject be the this value.
    // 2. Perform ? RequireInternalSlot(dateObject, [[DateValue]]).
    d := ThisDate(env, runtime.ThisArg(&*env, fp)) else {
        return NotADate(env)
    }
    // 3. Let t be dateObject.[[DateValue]].
    tv := DateValue(env, d)
    // 4. Let ns be ? NumberToBigInt(t) * Z(10**6).
    if !math.IsFinite(tv) {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Invalid time value")
    }
    // [[DateValue]] is TimeClipped (integral f64 in [-8.64e15, +8.64e15]), so Cast[i64](tv) is exact.
    ms := Cast[i64](tv)
    ns := num.I128.FromI64(ms).MulI64(NsPerMs) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Invalid time value")
    }
    // 5. Return ! CreateTemporalInstant(ns).
    t := runtime.Reserve(env, fp, 0, 1) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    return DateToTemporalInstantIn(env, &t, ns)
}

DateToTemporalInstantIn(env: mut runtime.Env, t: &runtime.Temps, ns: num.I128): word.Value {
    bi := DateInstantBigInt(env, ns)
    if word.IsSentinel(bi) {
        return bi
    }
    t.Store(mut *env.vs, 0, bi)
    sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(InstantInstanceType, realm.EncodeIntrinsicProto(realm.IntrinsicId.TemporalInstantProto), 0, 3, env.realm.Subspace(), 0)) else {
        return runtime.InternalIn(env)
    }
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    o := closure.NewObjectCell(mut h, sid, &rec, elements.KindPackedInt32, closure.NoSlots[..]) else {
        return runtime.InternalIn(env)
    }
    rooted_bi := t.Load(&*env.vs, 0)
    if !h.StoreRaw64(o.idx, o.size, OffInstantTag, MagicTemporalInstant) || !h.InitValue(o.idx, o.size, OffInstantNsVal, rooted_bi) || !h.StoreRaw32(o.idx, o.size, OffInstantRef, 0) || !h.StoreRaw32(o.idx, o.size, OffInstantAux32, 0) {
        return runtime.InternalIn(env)
    }
    return word.EncodeObjectUnchecked(o.idx)
}
