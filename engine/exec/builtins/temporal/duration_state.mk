// Why: All ten duration fields can outlive a collection during construction.
// What: Duration brand, field encodings and checked conversion to and from duration records.
// How: Root the shell and its temporary fields while boxing exact integers.

import oct_base.num
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.realm
import oct_object.shape
import runtime

// --- Temporal.Duration state ---

const DurStateSlots: u32 = 10

/// Returns `true` iff `v` has `[[InitializedTemporalDuration]]`.
export IsTemporalDuration(env: mut runtime.Env, v: word.Value): bool {
    return IsTemporalWithMagic(env, v, MagicTemporalDuration)
}

DecodeSlotToI128(env: &runtime.Env, w: word.Value): ?num.I128 {
    if word.IsInt32(w) {
        return some(num.I128.FromI64(i64(word.UnboxInt32(w))))
    }
    if word.IsBigInt(w) {
        return BigIntWordToI128(env, w)
    }
    return none
}

EncodeI128ToSlot(env: mut runtime.Env, v: num.I128): word.Value {
    i := v.ToI64() else { return I128ToBigIntWord(env, v) }
    if i >= -2_147_483_648 && i <= 2_147_483_647 {
        return word.BoxInt32(Trunc[i32](i))
    }
    return I128ToBigIntWord(env, v)
}

LoadDurationSlotWordsChecked(env: mut runtime.Env, idx: u32): ?[10]word.Value {
    var raw_w: [10]word.Value = [word.Undefined; 10]
    state_size := cell.OverflowCellSize(DurStateSlots)
    var h := runtime.HeapOf(mut *env.s)
    if env.ss.GetShape(h.ShapeId(idx)).instance_type != InstantInstanceType || h.LoadValue(idx, InstantCellBytes, OffInstantTag) != MagicTemporalDuration {
        return none
    }
    state_idx := h.LoadU32(idx, InstantCellBytes, OffInstantRef)
    for k in 0..10 {
        raw_w[k] = h.LoadValue(state_idx, state_size, cell.OverflowSlotOffset(Trunc[u32](Cast[u64](k))))
    }
    return some(raw_w)
}

/// Extracts `DurationRecord` from `this` (`Temporal.Duration`), else throws `TypeError` and returns `none`.
export RequireTemporalDuration(env: mut runtime.Env, this: word.Value): ?DurationRecord {
    if !word.IsObject(this) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Method called on incompatible receiver (expected Temporal.Duration)")
        return none
    }
    raw_w := LoadDurationSlotWordsChecked(env, word.RefIndex(this)) else {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Method called on incompatible receiver (expected Temporal.Duration)")
        return none
    }
    var vals: [10]num.I128 = [num.I128Zero; 10]
    for k in 0..10 {
        vals[k] = DecodeSlotToI128(&*env, raw_w[k]) else {
            _ = runtime.InternalIn(env)
            return none
        }
    }
    return some(DurationRecord(
        years: vals[0],
        months: vals[1],
        weeks: vals[2],
        days: vals[3],
        hours: vals[4],
        minutes: vals[5],
        seconds: vals[6],
        milliseconds: vals[7],
        microseconds: vals[8],
        nanoseconds: vals[9],
    ))
}

StoreDurationSlotFromTemps(env: mut runtime.Env, t: &runtime.Temps, proto_slot: u64, val_t: &runtime.Temps, k: int, state_size: u64): bool {
    var hc := runtime.HeapOf(mut *env.s)
    cur_shell := word.RefIndex(t.Load(&*env.vs, proto_slot))
    cur_state := hc.LoadU32(cur_shell, InstantCellBytes, OffInstantRef)
    return hc.StoreValue(cur_state, state_size, cell.OverflowSlotOffset(Trunc[u32](Cast[u64](k))), val_t.Load(&*env.vs, 0))
}

EncodeAndStoreDurationField(env: mut runtime.Env, t: &runtime.Temps, proto_slot: u64, val: num.I128, k: int, state_size: u64): word.Value {
    tv := runtime.ReserveTop(env, 1) else { return word.Exc }
    defer runtime.Release(env, tv)
    fw := EncodeI128ToSlot(env, val)
    if word.IsSentinel(fw) {
        return fw
    }
    tv.Store(mut *env.vs, 0, fw)
    if !StoreDurationSlotFromTemps(env, t, proto_slot, &tv, k, state_size) {
        return runtime.InternalIn(env)
    }
    return word.Undefined
}

/// Rounds `v` to `ℝ(𝔽(v))` (exact integer representable in IEEE-754 `f64`, zero `f64` arithmetic).
RoundFieldToF64Exact(v: num.I128): ?num.I128 {
    max_safe := num.I128.FromI64(9_007_199_254_740_992)
    abs_v := v.Abs() else { return none }
    if abs_v.Cmp(max_safe) <= 0 {
        return some(v)
    }
    return FiniteIntegralDoubleToI128(I128ToF64(v))
}

/// Converts each field of `DurationRecord` via `ℝ(𝔽(component))` per ECMA-Temporal `TemporalDurationFromInternal`.
NormalizeDurationToF64Components(d: &DurationRecord): ?DurationRecord {
    y := RoundFieldToF64Exact(d.years) else { return none }
    mo := RoundFieldToF64Exact(d.months) else { return none }
    w := RoundFieldToF64Exact(d.weeks) else { return none }
    da := RoundFieldToF64Exact(d.days) else { return none }
    h := RoundFieldToF64Exact(d.hours) else { return none }
    mi := RoundFieldToF64Exact(d.minutes) else { return none }
    s := RoundFieldToF64Exact(d.seconds) else { return none }
    ms := RoundFieldToF64Exact(d.milliseconds) else { return none }
    us := RoundFieldToF64Exact(d.microseconds) else { return none }
    ns := RoundFieldToF64Exact(d.nanoseconds) else { return none }
    return some(DurationRecord(years: y, months: mo, weeks: w, days: da, hours: h, minutes: mi, seconds: s, milliseconds: ms, microseconds: us, nanoseconds: ns))
}

// Temporal 7.5.18 CreateTemporalDuration (sec-temporal-createtemporalduration)
/// Allocates a `Temporal.Duration` holding `d` (`ℝ(𝔽(c))` rounded components), using `t[proto_slot]` rooted across BigInt slot allocations.
export CreateTemporalDuration(
    env: mut runtime.Env,
    t: &runtime.Temps,
    d: &DurationRecord,
    new_target_word: word.Value,
    proto_slot: u64,
): word.Value {
    norm := NormalizeDurationToF64Components(d) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Temporal.Duration out of range")
    }
    if !IsValidDuration(&norm) {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Temporal.Duration out of range")
    }
    if !ResolvePrototypeIntoSlot(env, t, realm.IntrinsicId.TemporalDurationProto, new_target_word, proto_slot) {
        return word.Exc
    }
    pk := TemporalRootProtoShapeKey(env, t, proto_slot, realm.IntrinsicId.TemporalDurationProto) else {
        return runtime.InternalIn(env)
    }
    owner_agent := if pk.owner != 0 { env.agent } else { none }
    sid := env.ss.GetOrCreateRootShape(owner_agent, shape.MakeRootShapeKey(InstantInstanceType, pk.key, 0, 3, env.realm.Subspace(), pk.owner)) else {
        return runtime.InternalIn(env)
    }
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    o := closure.NewObjectCell(mut h, sid, &rec, elements.KindPackedInt32, &closure.NoSlots) else {
        return runtime.InternalIn(env)
    }
    if !h.StoreRaw64(o.idx, o.size, OffInstantTag, MagicTemporalDuration) || !h.InitValue(o.idx, o.size, OffInstantNsVal, word.Undefined) || !h.StoreRaw32(o.idx, o.size, OffInstantRef, 0) || !h.StoreRaw32(o.idx, o.size, OffInstantAux32, 0) {
        return runtime.InternalIn(env)
    }
    t.Store(mut *env.vs, proto_slot, word.EncodeObjectUnchecked(o.idx))

    state_size := cell.OverflowCellSize(DurStateSlots)
    state_idx := h.Alloc(state_size, cell.InternalShapeOverflowStore, 0) else {
        return runtime.InternalIn(env)
    }
    if !h.StoreRaw32(state_idx, state_size, cell.OffOverflowHash, 0) || !h.StoreRaw32(state_idx, state_size, cell.OffOverflowCap, DurStateSlots) {
        return runtime.InternalIn(env)
    }
    for k in 0..10 {
        if !h.InitValue(state_idx, state_size, cell.OverflowSlotOffset(Trunc[u32](Cast[u64](k))), word.Undefined) {
            return runtime.InternalIn(env)
        }
    }
    shell_idx := word.RefIndex(t.Load(&*env.vs, proto_slot))
    if !h.StoreRef32(shell_idx, InstantCellBytes, OffInstantRef, state_idx) {
        return runtime.InternalIn(env)
    }

    fields_: [10]num.I128 = [norm.years, norm.months, norm.weeks, norm.days, norm.hours, norm.minutes, norm.seconds, norm.milliseconds, norm.microseconds, norm.nanoseconds]
    for k in 0..10 {
        st := EncodeAndStoreDurationField(env, t, proto_slot, fields_[k], k, state_size)
        if word.IsSentinel(st) {
            return st
        }
    }
    return t.Load(&*env.vs, proto_slot)
}
