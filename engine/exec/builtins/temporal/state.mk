// Why: Temporal objects share branded storage and traced prototypes.
// What: The cell layout, Instant state, common brand checks and exact BigInt conversions.
// How: Store the magic in an internal slot and root objects across allocating operations.

import builtins.bigint
import builtins.object
import oct_base.num
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.realm
import oct_object.shape
import oct_platform.vm
import objbigint = oct_object.bigint
import runtime

const InstantInstanceType: u16 = cell.InstanceGenerator
const InstantCellBytes: u64 = 40
const OffInstantTag: u64 = 16
const OffInstantNsVal: u64 = 24
const OffInstantRef: u64 = 32
const OffInstantAux32: u64 = 36

/// 64-bit magic identifier stored in internal word 0 of `Temporal.Instant` cells.
export const MagicTemporalInstant: u64 = 0x4C58_5449_0000_0001
/// 64-bit magic identifier stored in internal word 0 of `Temporal.PlainTime` cells.
export const MagicTemporalPlainTime: u64 = 0x4C58_5450_0000_0002
/// 64-bit magic identifier stored in internal word 0 of `Temporal.PlainDate` cells.
export const MagicTemporalPlainDate: u64 = 0x4C58_5444_0000_0003
/// 64-bit magic identifier stored in internal word 0 of `Temporal.PlainDateTime` cells.
export const MagicTemporalPlainDateTime: u64 = 0x4C58_544D_0000_0004
/// 64-bit magic identifier stored in internal word 0 of `Temporal.Duration` cells.
export const MagicTemporalDuration: u64 = 0x4C58_5455_0000_0005
/// 64-bit magic identifier stored in internal word 0 of `Temporal.PlainYearMonth` cells.
export const MagicTemporalPlainYearMonth: u64 = 0x4C58_5459_0000_0006
/// 64-bit magic identifier stored in internal word 0 of `Temporal.PlainMonthDay` cells.
export const MagicTemporalPlainMonthDay: u64 = 0x4C58_544E_0000_0007
/// 64-bit magic identifier stored in internal word 0 of `Temporal.ZonedDateTime` cells.
export const MagicTemporalZonedDateTime: u64 = 0x4C58_545A_0000_0008

/// Converts exact `num.I128` into a GC-managed JS `BigInt` word without intermediate `f64`.
export I128ToBigIntWord(env: mut runtime.Env, v: num.I128): word.Value {
    if v.IsZero() {
        return bigint.ZeroBigInt(env)
    }
    neg := v.IsNeg()
    mag := v.Abs() else {
        // Only possible for I128Min (`-2^127`), handled explicitly cleanly.
        limbs_min: [2]u64 = [0, 0x8000_0000_0000_0000]
        return bigint.NewBigIntWord(env, true, &limbs_min)
    }
    if mag.hi == 0 {
        limbs1: [1]u64 = [mag.lo]
        return bigint.NewBigIntWord(env, neg, &limbs1)
    }
    limbs2: [2]u64 = [mag.lo, Trunc[u64](mag.hi)]
    return bigint.NewBigIntWord(env, neg, &limbs2)
}

/// Decodes a JS `BigInt` word (`word.IsBigInt(v) == true`) to exact `num.I128`, or `none` if out of `I128` range.
export BigIntWordToI128(env: &runtime.Env, v: word.Value): ?num.I128 {
    idx := word.RefIndex(v)
    cl := objbigint.Cells(c: env.s.c, bt: &*env.s.bt)
    n := cl.LimbCount(idx)
    if n == 0 {
        return some(num.I128Zero)
    }
    neg := cl.IsNegative(idx)
    if n == 1 {
        lo := cl.Limb(idx, 1, 0)
        mag := num.I128.FromU64(lo)
        if neg {
            nmag := mag.Neg() else { return none }
            return some(nmag)
        }
        return some(mag)
    }
    if n == 2 {
        lo := cl.Limb(idx, 2, 0)
        hi := cl.Limb(idx, 2, 1)
        if neg && hi == 0x8000_0000_0000_0000 && lo == 0 {
            return some(num.I128Min)
        }
        if hi > 0x7FFF_FFFF_FFFF_FFFF {
            return none
        }
        mag := num.I128.FromWords(Trunc[i64](hi), lo)
        if neg {
            nmag := mag.Neg() else { return none }
            return some(nmag)
        }
        return some(mag)
    }
    return none
}

/// Returns `true` iff `v` is an object initialized as a `Temporal.Instant` (`[[InitializedTemporalInstant]]`).
export IsTemporalInstant(env: mut runtime.Env, v: word.Value): bool {
    if !word.IsObject(v) {
        return false
    }
    idx := word.RefIndex(v)
    var h := runtime.HeapOf(mut *env.s)
    if env.ss.GetShape(h.ShapeId(idx)).instance_type != InstantInstanceType {
        return false
    }
    return h.LoadValue(idx, InstantCellBytes, OffInstantTag) == MagicTemporalInstant
}

/// Extracts `[[EpochNanoseconds]]` as `num.I128` if `this` is a `Temporal.Instant`, else throws `TypeError` and returns `none`.
export RequireTemporalInstantNs(env: mut runtime.Env, this: word.Value): ?num.I128 {
    bi_word := LoadTemporalInstantWord(env, this) else {
        return none
    }
    ns := BigIntWordToI128(&*env, bi_word) else {
        _ = runtime.InternalIn(env)
        return none
    }
    return some(ns)
}

/// Extracts the BigInt `[[EpochNanoseconds]]` word directly from a verified `Temporal.Instant` cell.
export LoadTemporalInstantWord(env: mut runtime.Env, this: word.Value): ?word.Value {
    if !word.IsObject(this) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Method called on incompatible receiver")
        return none
    }
    idx := word.RefIndex(this)
    var h := runtime.HeapOf(mut *env.s)
    if env.ss.GetShape(h.ShapeId(idx)).instance_type != InstantInstanceType || h.LoadValue(idx, InstantCellBytes, OffInstantTag) != MagicTemporalInstant {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Method called on incompatible receiver")
        return none
    }
    return some(h.LoadValue(idx, InstantCellBytes, OffInstantNsVal))
}

/// Builds root-shape `(key, owner)` for prototype in `t[proto_slot]` falling back to `%Temporal.Instant.prototype%`.
InstantRootProtoShapeKey(env: mut runtime.Env, t: &runtime.Temps, proto_slot: u64): vm.Error!(key: u64, owner: u32) {
    fallback := realm.IntrinsicId.TemporalInstantProto
    fallback_obj := env.realm.GetIntrinsic(fallback)
    proto_val := t.Load(&*env.vs, proto_slot)
    if word.IsObject(proto_val) && proto_val != fallback_obj {
        var h := runtime.HeapOf(mut *env.s)
        info := try runtime.PrototypeKey(mut h, env.ss, word.RefIndex(t.Load(&*env.vs, proto_slot)))
        owner := if info.private { env.realm.AgentId() } else { u32(0) }
        return (key: info.key, owner: owner)
    }
    return (key: realm.EncodeIntrinsicProto(fallback), owner: 0)
}

// Temporal 8.5.4 CreateTemporalInstant (sec-temporal-createtemporalinstant)
/// Allocates a `Temporal.Instant` holding `epoch_ns`, using prototype from `new_target_word` (or `%Temporal.Instant.prototype%`).
/// Roots all live words across allocations in `t[proto_slot]` and `t[bi_slot]`.
export CreateTemporalInstant(
    env: mut runtime.Env,
    t: &runtime.Temps,
    epoch_ns: num.I128,
    new_target_word: word.Value,
    proto_slot: u64,
    bi_slot: u64,
): word.Value {
    if !IsValidEpochNanoseconds(epoch_ns) {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Instant epoch nanoseconds out of range")
    }
    // 1. Resolve prototype before BigInt/cell allocation.
    t.Store(mut *env.vs, proto_slot, env.realm.GetIntrinsic(realm.IntrinsicId.TemporalInstantProto))
    if !word.IsUndefined(new_target_word) {
        if custom_proto := object.PrototypeFrom(env, new_target_word, realm.IntrinsicId.TemporalInstantProto) {
            if word.IsSentinel(custom_proto) {
                return custom_proto
            }
            if word.IsObject(custom_proto) {
                t.Store(mut *env.vs, proto_slot, custom_proto)
            }
        }
    }
    // 2. Allocate BigInt word and root in `t[bi_slot]` so `GetOrCreateRootShape` / `NewObjectCell` cannot lose it across GC.
    bi := I128ToBigIntWord(env, epoch_ns)
    if word.IsSentinel(bi) {
        return bi
    }
    t.Store(mut *env.vs, bi_slot, bi)

    pk := InstantRootProtoShapeKey(env, t, proto_slot) else {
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
    rooted_bi := t.Load(&*env.vs, bi_slot)
    if !h.StoreRaw64(o.idx, o.size, OffInstantTag, MagicTemporalInstant) || !h.InitValue(o.idx, o.size, OffInstantNsVal, rooted_bi) || !h.StoreRaw32(o.idx, o.size, OffInstantRef, 0) || !h.StoreRaw32(o.idx, o.size, OffInstantAux32, 0) {
        return runtime.InternalIn(env)
    }
    return word.EncodeObjectUnchecked(o.idx)
}

// Temporal 8.5.2 ToTemporalInstant (sec-temporal-totemporalinstant)
/// Coerces `t[arg_slot]` (`Temporal.Instant`, `Temporal.ZonedDateTime`, or ISO instant string/ToPrimitive(string)) to `I128` epoch nanoseconds.
export ToTemporalInstant(env: mut runtime.Env, t: &runtime.Temps, arg_slot: u64): ?num.I128 {
    if word.IsObject(t.Load(&*env.vs, arg_slot)) {
        if IsTemporalInstant(env, t.Load(&*env.vs, arg_slot)) {
            return RequireTemporalInstantNs(env, t.Load(&*env.vs, arg_slot))
        }
        if IsTemporalZonedDateTime(env, t.Load(&*env.vs, arg_slot)) {
            zdt := RequireTemporalZonedDateTime(env, t.Load(&*env.vs, arg_slot)) else { return none }
            return some(zdt.epoch_ns)
        }
        prim := runtime.ToPrimitive(env, t.Load(&*env.vs, arg_slot), runtime.Hint.String)
        if word.IsSentinel(prim) {
            return none
        }
        t.Store(mut *env.vs, arg_slot, prim)
    }
    v := t.Load(&*env.vs, arg_slot)
    if !word.IsString(v) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Temporal.Instant expects an Instant or ISO string")
        return none
    }
    b := StringWordBytes(env, v) else {
        _ = runtime.InternalIn(env)
        return none
    }
    ns := ParseTemporalInstantString(b) else {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Invalid Temporal.Instant ISO string")
        return none
    }
    return some(ns)
}

// --- Shared prototype resolution & Temporal object brand checks ---

TemporalRootProtoShapeKey(env: mut runtime.Env, t: &runtime.Temps, proto_slot: u64, fallback: realm.IntrinsicId): vm.Error!(key: u64, owner: u32) {
    fallback_obj := env.realm.GetIntrinsic(fallback)
    proto_val := t.Load(&*env.vs, proto_slot)
    if word.IsObject(proto_val) && proto_val != fallback_obj {
        var h := runtime.HeapOf(mut *env.s)
        info := try runtime.PrototypeKey(mut h, env.ss, word.RefIndex(t.Load(&*env.vs, proto_slot)))
        owner := if info.private { env.realm.AgentId() } else { u32(0) }
        return (key: info.key, owner: owner)
    }
    return (key: realm.EncodeIntrinsicProto(fallback), owner: 0)
}

ResolvePrototypeIntoSlot(env: mut runtime.Env, t: &runtime.Temps, fallback: realm.IntrinsicId, new_target_word: word.Value, proto_slot: u64): bool {
    t.Store(mut *env.vs, proto_slot, env.realm.GetIntrinsic(fallback))
    if !word.IsUndefined(new_target_word) {
        if custom_proto := object.PrototypeFrom(env, new_target_word, fallback) {
            if word.IsSentinel(custom_proto) {
                return false
            }
            if word.IsObject(custom_proto) {
                t.Store(mut *env.vs, proto_slot, custom_proto)
            }
        }
    }
    return true
}

IsTemporalWithMagic(env: mut runtime.Env, v: word.Value, magic: u64): bool {
    if !word.IsObject(v) {
        return false
    }
    idx := word.RefIndex(v)
    var h := runtime.HeapOf(mut *env.s)
    if env.ss.GetShape(h.ShapeId(idx)).instance_type != InstantInstanceType {
        return false
    }
    return h.LoadValue(idx, InstantCellBytes, OffInstantTag) == magic
}

/// Returns `true` iff `v` is any Temporal instance (`Instant`, `PlainTime`, `PlainDate`, `PlainDateTime`, `Duration`, `PlainYearMonth`, `PlainMonthDay`, or `ZonedDateTime`).
export IsTemporalObject(env: mut runtime.Env, v: word.Value): bool {
    if !word.IsObject(v) {
        return false
    }
    idx := word.RefIndex(v)
    var h := runtime.HeapOf(mut *env.s)
    if env.ss.GetShape(h.ShapeId(idx)).instance_type != InstantInstanceType {
        return false
    }
    tag := h.LoadValue(idx, InstantCellBytes, OffInstantTag)
    return tag == MagicTemporalInstant || tag == MagicTemporalPlainTime || tag == MagicTemporalPlainDate || tag == MagicTemporalPlainDateTime || tag == MagicTemporalDuration || tag == MagicTemporalPlainYearMonth || tag == MagicTemporalPlainMonthDay || tag == MagicTemporalZonedDateTime
}

// Temporal 13.43 RejectObjectWithCalendarOrTimeZone (sec-temporal-rejectobjectwithcalendarortimezone)
/// Rejects Temporal instances (`[[InitializedTemporal*]]`) and objects with defined `calendar` or `timeZone` properties (`TypeError`).
export RejectObjectWithCalendarOrTimeZone(env: mut runtime.Env, t: &runtime.Temps, obj_slot: u64): bool {
    obj := t.Load(&*env.vs, obj_slot)
    if IsTemporalObject(env, obj) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "with() does not accept a Temporal object")
        return false
    }
    cal := GetOptionProperty(env, t, obj_slot, "calendar")
    if word.IsSentinel(cal) {
        return false
    }
    if !word.IsUndefined(cal) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "with() object cannot have a 'calendar' property")
        return false
    }
    tz := GetOptionProperty(env, t, obj_slot, "timeZone")
    if word.IsSentinel(tz) {
        return false
    }
    if !word.IsUndefined(tz) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "with() object cannot have a 'timeZone' property")
        return false
    }
    return true
}

/// Packs `(hour, minute, second)` into 24 bits of a `u32`.
PackHMS(t: TimeRecord): u32 {
    return (Trunc[u32](Cast[u64](t.hour)) << 16) | (Trunc[u32](Cast[u64](t.minute)) << 8) | Trunc[u32](Cast[u64](t.second))
}

/// Unpacks `(hour, minute, second)` and `sub_ns` (`0..999_999_999`) into a `TimeRecord`.
UnpackTime(hms_u32: u32, sub_ns: i32): TimeRecord {
    h := Cast[i32]((hms_u32 >> 16) & 0xFF)
    m := Cast[i32]((hms_u32 >> 8) & 0xFF)
    s := Cast[i32](hms_u32 & 0xFF)
    ms := sub_ns / 1_000_000
    us := (sub_ns / 1_000) % 1_000
    ns := sub_ns % 1_000
    return TimeRecord(hour: h, minute: m, second: s, millisecond: ms, microsecond: us, nanosecond: ns)
}

/// Packs `ISODate` (`year in [-271821, 275760]`, `month in 1..12`, `day in 1..31`) into 29 bits of a `u32`.
PackISODate(d: ISODate): u32 {
    y_off := Trunc[u32](d.year + 300_000)
    return (y_off << 9) | (Trunc[u32](Cast[u64](d.month)) << 5) | Trunc[u32](Cast[u64](d.day))
}

/// Unpacks a `u32` encoded by `PackISODate` into `ISODate`.
UnpackISODate(packed: u32): ISODate {
    y := Cast[i64](packed >> 9) - 300_000
    m := Cast[i32]((packed >> 5) & 0xF)
    d := Cast[i32](packed & 0x1F)
    return ISODate(year: y, month: m, day: d)
}
