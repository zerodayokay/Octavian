// Why: All Temporal objects share a uniform GC-traced cell representation, BigInt/I128 conversions, and ToTemporal* argument coercions.
//
// What: MagicTemporal*, RelativeToKind, I128ToBigIntWord, BigIntWordToI128, and IsTemporal* / RequireTemporal* / CreateTemporal* / ToTemporal* helpers for all 8 Temporal types.
//
// How: Uses tagged 40-byte InstanceGenerator cells with optional InstanceInternalOverflow slots and roots intermediate values in runtime.Temps across allocations.

import builtins.bigint
import builtins.object
import builtins.string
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

/// Outcome of `ToRelativeTemporalObject`.
export enum RelativeToKind: u8 {
    None
    Plain
    Zoned
}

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

// --- Temporal.PlainTime state & coercion ---

/// Returns `true` iff `v` has `[[InitializedTemporalTime]]`.
export IsTemporalPlainTime(env: mut runtime.Env, v: word.Value): bool {
    return IsTemporalWithMagic(env, v, MagicTemporalPlainTime)
}

/// Extracts `TimeRecord` from `this` (`Temporal.PlainTime`), else throws `TypeError` and returns `none`.
export RequireTemporalPlainTime(env: mut runtime.Env, this: word.Value): ?TimeRecord {
    if !word.IsObject(this) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Method called on incompatible receiver (expected Temporal.PlainTime)")
        return none
    }
    idx := word.RefIndex(this)
    var h := runtime.HeapOf(mut *env.s)
    if env.ss.GetShape(h.ShapeId(idx)).instance_type != InstantInstanceType || h.LoadValue(idx, InstantCellBytes, OffInstantTag) != MagicTemporalPlainTime {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Method called on incompatible receiver (expected Temporal.PlainTime)")
        return none
    }
    sub_ns := word.UnboxInt32(h.LoadValue(idx, InstantCellBytes, OffInstantNsVal))
    hms := h.LoadU32(idx, InstantCellBytes, OffInstantAux32)
    return some(UnpackTime(hms, sub_ns))
}

// Temporal 4.5.5 CreateTemporalTime (sec-temporal-createtemporaltime)
/// Allocates a `Temporal.PlainTime` holding `tr`, rooted via `t[proto_slot]`.
export CreateTemporalPlainTime(
    env: mut runtime.Env,
    t: &runtime.Temps,
    tr: TimeRecord,
    new_target_word: word.Value,
    proto_slot: u64,
): word.Value {
    if !IsValidTime(tr.hour, tr.minute, tr.second, tr.millisecond, tr.microsecond, tr.nanosecond) {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Temporal.PlainTime fields out of range")
    }
    if !ResolvePrototypeIntoSlot(env, t, realm.IntrinsicId.TemporalPlainTimeProto, new_target_word, proto_slot) {
        return word.Exc
    }
    pk := TemporalRootProtoShapeKey(env, t, proto_slot, realm.IntrinsicId.TemporalPlainTimeProto) else {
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
    sub_ns := tr.millisecond * 1_000_000 + tr.microsecond * 1_000 + tr.nanosecond
    if !h.StoreRaw64(o.idx, o.size, OffInstantTag, MagicTemporalPlainTime) || !h.InitValue(o.idx, o.size, OffInstantNsVal, word.BoxInt32(sub_ns)) || !h.StoreRaw32(o.idx, o.size, OffInstantRef, 0) || !h.StoreRaw32(o.idx, o.size, OffInstantAux32, PackHMS(tr)) {
        return runtime.InternalIn(env)
    }
    return word.EncodeObjectUnchecked(o.idx)
}

ReadOptIntTruncField(env: mut runtime.Env, t: &runtime.Temps, obj_slot: u64, name: str, fallback: i64, any_def: mut bool): ?i64 {
    raw := GetOptionProperty(env, t, obj_slot, name)
    if word.IsSentinel(raw) {
        return none
    }
    if word.IsUndefined(raw) {
        return some(fallback)
    }
    *any_def = true
    iv := ToIntegerWithTruncation(env, raw) else { return none }
    i64_v := iv.ToI64() else {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Temporal field out of range")
        return none
    }
    return some(i64_v)
}

// Temporal 4.5.2 ToTemporalTime (sec-temporal-totemporaltime)
/// Coerces `t[arg_slot]` (`PlainTime`, `PlainDateTime`, Object bag, or ISO String) into `TimeRecord`.
export ToTemporalTime(env: mut runtime.Env, t: &runtime.Temps, arg_slot: u64, opts_slot: u64, has_opts: bool): ?TimeRecord {
    item := t.Load(&*env.vs, arg_slot)
    if word.IsObject(item) {
        if IsTemporalPlainTime(env, t.Load(&*env.vs, arg_slot)) {
            if has_opts {
                _ = GetTemporalOverflowOption(env, t, opts_slot) else { return none }
            }
            return RequireTemporalPlainTime(env, t.Load(&*env.vs, arg_slot))
        }
        if IsTemporalPlainDateTime(env, t.Load(&*env.vs, arg_slot)) {
            if has_opts {
                _ = GetTemporalOverflowOption(env, t, opts_slot) else { return none }
            }
            pdt := RequireTemporalPlainDateTime(env, t.Load(&*env.vs, arg_slot)) else { return none }
            return some(pdt.dt.time)
        }
        if IsTemporalZonedDateTime(env, t.Load(&*env.vs, arg_slot)) {
            if has_opts {
                _ = GetTemporalOverflowOption(env, t, opts_slot) else { return none }
            }
            zdt := RequireTemporalZonedDateTime(env, t.Load(&*env.vs, arg_slot)) else { return none }
            off_ns := GetTimeZoneOffsetNanoseconds(&zdt.tz, zdt.epoch_ns) else {
                _ = runtime.InternalIn(env)
                return none
            }
            dt := GetISODateTimeFor(zdt.epoch_ns, off_ns) else {
                _ = runtime.InternalIn(env)
                return none
            }
            return some(dt.time)
        }
        var any_def := false
        hour := ReadOptIntTruncField(env, t, arg_slot, "hour", 0, mut any_def) else { return none }
        us := ReadOptIntTruncField(env, t, arg_slot, "microsecond", 0, mut any_def) else { return none }
        ms := ReadOptIntTruncField(env, t, arg_slot, "millisecond", 0, mut any_def) else { return none }
        minute := ReadOptIntTruncField(env, t, arg_slot, "minute", 0, mut any_def) else { return none }
        ns := ReadOptIntTruncField(env, t, arg_slot, "nanosecond", 0, mut any_def) else { return none }
        second := ReadOptIntTruncField(env, t, arg_slot, "second", 0, mut any_def) else { return none }
        if !any_def {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "PlainTime-like object must define at least one time property")
            return none
        }
        overflow := if has_opts {
            GetTemporalOverflowOption(env, t, opts_slot) else { return none }
        } else {
            TemporalOverflow.Constrain
        }
        tr := RegulateTime(hour, minute, second, ms, us, ns, overflow) else {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Time field out of range")
            return none
        }
        return some(tr)
    }
    if word.IsString(item) {
        b := StringWordBytes(env, item) else {
            _ = runtime.InternalIn(env)
            return none
        }
        tr := ParseTemporalTimeString(b) else {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Invalid Temporal.PlainTime ISO string")
            return none
        }
        if has_opts {
            _ = GetTemporalOverflowOption(env, t, opts_slot) else { return none }
        }
        return some(tr)
    }
    _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Temporal.PlainTime expects a PlainTime, object, or ISO string")
    return none
}

// --- Temporal.PlainDate state & coercion ---

/// Returns `true` iff `v` has `[[InitializedTemporalDate]]`.
export IsTemporalPlainDate(env: mut runtime.Env, v: word.Value): bool {
    return IsTemporalWithMagic(env, v, MagicTemporalPlainDate)
}

/// Extracts `(date, calendar)` from `this` (`Temporal.PlainDate`), else throws `TypeError` and returns `none`.
export RequireTemporalPlainDate(env: mut runtime.Env, this: word.Value): ?(date: ISODate, calendar: TemporalCalendarId) {
    if !word.IsObject(this) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Method called on incompatible receiver (expected Temporal.PlainDate)")
        return none
    }
    idx := word.RefIndex(this)
    var h := runtime.HeapOf(mut *env.s)
    if env.ss.GetShape(h.ShapeId(idx)).instance_type != InstantInstanceType || h.LoadValue(idx, InstantCellBytes, OffInstantTag) != MagicTemporalPlainDate {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Method called on incompatible receiver (expected Temporal.PlainDate)")
        return none
    }
    packed := h.LoadU32(idx, InstantCellBytes, OffInstantAux32)
    return some((date: UnpackISODate(packed), calendar: TemporalCalendarId.Iso8601))
}

// Temporal 3.5.3 CreateTemporalDate (sec-temporal-createtemporaldate)
/// Allocates a `Temporal.PlainDate` holding `iso_date` and `calendar` (`"iso8601"`), rooting in `t[proto_slot]` and `t[aux_slot]`.
export CreateTemporalPlainDate(
    env: mut runtime.Env,
    t: &runtime.Temps,
    iso_date: ISODate,
    calendar: TemporalCalendarId,
    new_target_word: word.Value,
    proto_slot: u64,
    aux_slot: u64,
): word.Value {
    _ = calendar
    if !IsValidISODate(iso_date.year, iso_date.month, iso_date.day) || !ISODateWithinLimits(iso_date) {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Temporal.PlainDate out of range")
    }
    if !ResolvePrototypeIntoSlot(env, t, realm.IntrinsicId.TemporalPlainDateProto, new_target_word, proto_slot) {
        return word.Exc
    }
    cal_w := string.NamedString(env, CalendarIdIso8601)
    if word.IsSentinel(cal_w) {
        return cal_w
    }
    t.Store(mut *env.vs, aux_slot, cal_w)
    pk := TemporalRootProtoShapeKey(env, t, proto_slot, realm.IntrinsicId.TemporalPlainDateProto) else {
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
    rooted_cal := t.Load(&*env.vs, aux_slot)
    if !h.StoreRaw64(o.idx, o.size, OffInstantTag, MagicTemporalPlainDate) || !h.InitValue(o.idx, o.size, OffInstantNsVal, rooted_cal) || !h.StoreRaw32(o.idx, o.size, OffInstantRef, 0) || !h.StoreRaw32(o.idx, o.size, OffInstantAux32, PackISODate(iso_date)) {
        return runtime.InternalIn(env)
    }
    return word.EncodeObjectUnchecked(o.idx)
}

/// Reads `calendar` property from `t[obj_slot]` (`TemporalCalendarId.Iso8601` default if `undefined`).
ReadCalendarProp(env: mut runtime.Env, t: &runtime.Temps, obj_slot: u64): ?TemporalCalendarId {
    raw := GetOptionProperty(env, t, obj_slot, "calendar")
    if word.IsSentinel(raw) {
        return none
    }
    if word.IsUndefined(raw) {
        return some(TemporalCalendarId.Iso8601)
    }
    return ToTemporalCalendarIdentifier(env, raw)
}

/// Reads `monthCode` property syntax from `t[obj_slot]`, returning `some(none)` if `undefined`, `some(some(parts))` if syntactically valid, `none` on error.
ReadMonthCodeProp(env: mut runtime.Env, t: &runtime.Temps, obj_slot: u64): ?(?MonthCodeParts) {
    raw := GetOptionProperty(env, t, obj_slot, "monthCode")
    if word.IsSentinel(raw) {
        return none
    }
    if word.IsUndefined(raw) {
        return some(none)
    }
    sv := runtime.ToPrimitive(env, raw, runtime.Hint.String)
    if word.IsSentinel(sv) {
        return none
    }
    if !word.IsString(sv) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Temporal monthCode must resolve to a string")
        return none
    }
    b := StringWordBytes(env, sv) else {
        _ = runtime.InternalIn(env)
        return none
    }
    mc := ParseMonthCodeSyntax(b) else {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Invalid Temporal monthCode syntax")
        return none
    }
    return some(some(mc))
}

/// Validates ISO 8601 `month` and `monthCode` suitability & consistency after type/required-field checks (`CalendarResolveFields`).
ResolveMonthAndMonthCode(env: mut runtime.Env, month_opt: ?i64, mc_opt: ?MonthCodeParts): ?i64 {
    if mc := mc_opt {
        if mc.is_leap || mc.month < 1 || mc.month > 12 {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Invalid ISO 8601 monthCode")
            return none
        }
        if m := month_opt {
            if m != Cast[i64](mc.month) {
                _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Conflicting month and monthCode")
                return none
            }
            return some(m)
        }
        return some(Cast[i64](mc.month))
    }
    if m := month_opt {
        return some(m)
    }
    _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Missing month or monthCode")
    return none
}

// Temporal 3.5.2 ToTemporalDate (sec-temporal-totemporaldate)
/// Coerces `t[arg_slot]` (`PlainDate`, `PlainDateTime`, Object bag, or ISO String) into `(ISODate, calendar)`.
export ToTemporalDate(env: mut runtime.Env, t: &runtime.Temps, arg_slot: u64, opts_slot: u64, has_opts: bool): ?(date: ISODate, calendar: TemporalCalendarId) {
    item := t.Load(&*env.vs, arg_slot)
    if word.IsObject(item) {
        if IsTemporalPlainDate(env, t.Load(&*env.vs, arg_slot)) {
            if has_opts {
                _ = GetTemporalOverflowOption(env, t, opts_slot) else { return none }
            }
            return RequireTemporalPlainDate(env, t.Load(&*env.vs, arg_slot))
        }
        if IsTemporalPlainDateTime(env, t.Load(&*env.vs, arg_slot)) {
            if has_opts {
                _ = GetTemporalOverflowOption(env, t, opts_slot) else { return none }
            }
            pdt := RequireTemporalPlainDateTime(env, t.Load(&*env.vs, arg_slot)) else { return none }
            return some((date: pdt.dt.date, calendar: pdt.calendar))
        }
        if IsTemporalZonedDateTime(env, t.Load(&*env.vs, arg_slot)) {
            if has_opts {
                _ = GetTemporalOverflowOption(env, t, opts_slot) else { return none }
            }
            zdt := RequireTemporalZonedDateTime(env, t.Load(&*env.vs, arg_slot)) else { return none }
            off_ns := GetTimeZoneOffsetNanoseconds(&zdt.tz, zdt.epoch_ns) else {
                _ = runtime.InternalIn(env)
                return none
            }
            dt := GetISODateTimeFor(zdt.epoch_ns, off_ns) else {
                _ = runtime.InternalIn(env)
                return none
            }
            return some((date: dt.date, calendar: zdt.calendar))
        }
        // Alphabetical property reads: calendar, day, month, monthCode, year.
        cal := ReadCalendarProp(env, t, arg_slot) else { return none }
        var day_def := false
        day := ReadOptIntTruncField(env, t, arg_slot, "day", 0, mut day_def) else { return none }
        var month_def := false
        month_raw := ReadOptIntTruncField(env, t, arg_slot, "month", 0, mut month_def) else { return none }
        mc_opt := ReadMonthCodeProp(env, t, arg_slot) else { return none }
        var year_def := false
        year := ReadOptIntTruncField(env, t, arg_slot, "year", 0, mut year_def) else { return none }
        // Type/required validation BEFORE range validation (`CalendarResolveFields`).
        if !day_def {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Missing required 'day' property")
            return none
        }
        if !year_def {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Missing required 'year' property")
            return none
        }
        if !month_def && mc_opt.IsNone() {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Missing month or monthCode")
            return none
        }
        overflow := if has_opts {
            GetTemporalOverflowOption(env, t, opts_slot) else { return none }
        } else {
            TemporalOverflow.Constrain
        }
        if day <= 0 {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Temporal 'day' must be > 0")
            return none
        }
        if month_def && month_raw <= 0 {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Temporal 'month' must be > 0")
            return none
        }
        month_opt: ?i64 = if month_def { some(month_raw) } else { none }
        month := ResolveMonthAndMonthCode(env, month_opt, mc_opt) else { return none }
        iso := RegulateISODate(year, month, day, overflow) else {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Temporal.PlainDate fields out of range")
            return none
        }
        if !ISODateWithinLimits(iso) {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Temporal.PlainDate out of representable range")
            return none
        }
        return some((date: iso, calendar: cal))
    }
    if word.IsString(item) {
        b := StringWordBytes(env, item) else {
            _ = runtime.InternalIn(env)
            return none
        }
        iso := ParseTemporalPlainDateString(b) else {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Invalid Temporal.PlainDate ISO string")
            return none
        }
        if has_opts {
            _ = GetTemporalOverflowOption(env, t, opts_slot) else { return none }
        }
        return some((date: iso, calendar: TemporalCalendarId.Iso8601))
    }
    _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Temporal.PlainDate expects a PlainDate, object, or ISO string")
    return none
}

// --- Temporal.PlainDateTime state & coercion ---

const PdtStateSlots: u32 = 3
const PdtSlotDate: u32 = 0
const PdtSlotHms: u32 = 1
const PdtSlotSubNs: u32 = 2

/// Returns `true` iff `v` has `[[InitializedTemporalDateTime]]`.
export IsTemporalPlainDateTime(env: mut runtime.Env, v: word.Value): bool {
    return IsTemporalWithMagic(env, v, MagicTemporalPlainDateTime)
}

/// Extracts `(dt, calendar)` from `this` (`Temporal.PlainDateTime`), else throws `TypeError` and returns `none`.
export RequireTemporalPlainDateTime(env: mut runtime.Env, this: word.Value): ?(dt: ISODateTime, calendar: TemporalCalendarId) {
    if !word.IsObject(this) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Method called on incompatible receiver (expected Temporal.PlainDateTime)")
        return none
    }
    idx := word.RefIndex(this)
    var h := runtime.HeapOf(mut *env.s)
    if env.ss.GetShape(h.ShapeId(idx)).instance_type != InstantInstanceType || h.LoadValue(idx, InstantCellBytes, OffInstantTag) != MagicTemporalPlainDateTime {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Method called on incompatible receiver (expected Temporal.PlainDateTime)")
        return none
    }
    state_idx := h.LoadU32(idx, InstantCellBytes, OffInstantRef)
    state_size := cell.OverflowCellSize(PdtStateSlots)
    packed_date := Trunc[u32](Cast[i64](word.UnboxInt32(h.LoadValue(state_idx, state_size, cell.OverflowSlotOffset(PdtSlotDate)))))
    packed_hms := Trunc[u32](Cast[i64](word.UnboxInt32(h.LoadValue(state_idx, state_size, cell.OverflowSlotOffset(PdtSlotHms)))))
    sub_ns := word.UnboxInt32(h.LoadValue(state_idx, state_size, cell.OverflowSlotOffset(PdtSlotSubNs)))
    return some((dt: ISODateTime(date: UnpackISODate(packed_date), time: UnpackTime(packed_hms, sub_ns)), calendar: TemporalCalendarId.Iso8601))
}

// Temporal 5.5.4 CreateTemporalDateTime (sec-temporal-createtemporaldatetime)
/// Allocates a `Temporal.PlainDateTime` holding `dt` and `calendar`, rooting in `t[proto_slot]` and `t[aux_slot]`.
export CreateTemporalPlainDateTime(
    env: mut runtime.Env,
    t: &runtime.Temps,
    dt: ISODateTime,
    calendar: TemporalCalendarId,
    new_target_word: word.Value,
    proto_slot: u64,
    aux_slot: u64,
): word.Value {
    _ = calendar
    if !IsValidISODate(dt.date.year, dt.date.month, dt.date.day) || !IsValidTime(dt.time.hour, dt.time.minute, dt.time.second, dt.time.millisecond, dt.time.microsecond, dt.time.nanosecond) || !ISODateTimeWithinLimits(dt) {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Temporal.PlainDateTime out of range")
    }
    if !ResolvePrototypeIntoSlot(env, t, realm.IntrinsicId.TemporalPlainDateTimeProto, new_target_word, proto_slot) {
        return word.Exc
    }
    cal_w := string.NamedString(env, CalendarIdIso8601)
    if word.IsSentinel(cal_w) {
        return cal_w
    }
    t.Store(mut *env.vs, aux_slot, cal_w)
    pk := TemporalRootProtoShapeKey(env, t, proto_slot, realm.IntrinsicId.TemporalPlainDateTimeProto) else {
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
    rooted_cal := t.Load(&*env.vs, aux_slot)
    if !h.StoreRaw64(o.idx, o.size, OffInstantTag, MagicTemporalPlainDateTime) || !h.InitValue(o.idx, o.size, OffInstantNsVal, rooted_cal) || !h.StoreRaw32(o.idx, o.size, OffInstantRef, 0) || !h.StoreRaw32(o.idx, o.size, OffInstantAux32, 0) {
        return runtime.InternalIn(env)
    }
    t.Store(mut *env.vs, proto_slot, word.EncodeObjectUnchecked(o.idx))

    state_size := cell.OverflowCellSize(PdtStateSlots)
    state_idx := h.Alloc(state_size, cell.InternalShapeOverflowStore, 0) else {
        return runtime.InternalIn(env)
    }
    sub_ns := dt.time.millisecond * 1_000_000 + dt.time.microsecond * 1_000 + dt.time.nanosecond
    if !h.StoreRaw32(state_idx, state_size, cell.OffOverflowHash, 0) || !h.StoreRaw32(state_idx, state_size, cell.OffOverflowCap, PdtStateSlots) {
        return runtime.InternalIn(env)
    }
    if !h.InitValue(state_idx, state_size, cell.OverflowSlotOffset(PdtSlotDate), word.BoxInt32(Trunc[i32](Cast[u64](PackISODate(dt.date))))) || !h.InitValue(state_idx, state_size, cell.OverflowSlotOffset(PdtSlotHms), word.BoxInt32(Trunc[i32](Cast[u64](PackHMS(dt.time))))) || !h.InitValue(state_idx, state_size, cell.OverflowSlotOffset(PdtSlotSubNs), word.BoxInt32(sub_ns)) {
        return runtime.InternalIn(env)
    }
    shell_idx := word.RefIndex(t.Load(&*env.vs, proto_slot))
    if !h.StoreRef32(shell_idx, InstantCellBytes, OffInstantRef, state_idx) {
        return runtime.InternalIn(env)
    }
    return t.Load(&*env.vs, proto_slot)
}

// Temporal 5.5.2 ToTemporalDateTime (sec-temporal-totemporaldatetime)
/// Coerces `t[arg_slot]` (`PlainDateTime`, `PlainDate`, Object bag, or ISO String) into `(ISODateTime, calendar)`.
export ToTemporalDateTime(env: mut runtime.Env, t: &runtime.Temps, arg_slot: u64, opts_slot: u64, has_opts: bool): ?(dt: ISODateTime, calendar: TemporalCalendarId) {
    item := t.Load(&*env.vs, arg_slot)
    if word.IsObject(item) {
        if IsTemporalPlainDateTime(env, t.Load(&*env.vs, arg_slot)) {
            if has_opts {
                _ = GetTemporalOverflowOption(env, t, opts_slot) else { return none }
            }
            return RequireTemporalPlainDateTime(env, t.Load(&*env.vs, arg_slot))
        }
        if IsTemporalPlainDate(env, t.Load(&*env.vs, arg_slot)) {
            if has_opts {
                _ = GetTemporalOverflowOption(env, t, opts_slot) else { return none }
            }
            pd := RequireTemporalPlainDate(env, t.Load(&*env.vs, arg_slot)) else { return none }
            res_dt := ISODateTime(date: pd.date, time: MidnightTimeRecord())
            if !ISODateTimeWithinLimits(res_dt) {
                _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Temporal.PlainDateTime out of representable range")
                return none
            }
            return some((dt: res_dt, calendar: pd.calendar))
        }
        if IsTemporalZonedDateTime(env, t.Load(&*env.vs, arg_slot)) {
            if has_opts {
                _ = GetTemporalOverflowOption(env, t, opts_slot) else { return none }
            }
            zdt := RequireTemporalZonedDateTime(env, t.Load(&*env.vs, arg_slot)) else { return none }
            off_ns := GetTimeZoneOffsetNanoseconds(&zdt.tz, zdt.epoch_ns) else {
                _ = runtime.InternalIn(env)
                return none
            }
            dt := GetISODateTimeFor(zdt.epoch_ns, off_ns) else {
                _ = runtime.InternalIn(env)
                return none
            }
            if !ISODateTimeWithinLimits(dt) {
                _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Temporal.PlainDateTime out of representable range")
                return none
            }
            return some((dt: dt, calendar: zdt.calendar))
        }
        // Alphabetical reads: calendar, day, hour, microsecond, millisecond, minute, month, monthCode, nanosecond, second, year.
        cal := ReadCalendarProp(env, t, arg_slot) else { return none }
        var day_def := false
        day := ReadOptIntTruncField(env, t, arg_slot, "day", 0, mut day_def) else { return none }
        var dummy := false
        hour := ReadOptIntTruncField(env, t, arg_slot, "hour", 0, mut dummy) else { return none }
        us := ReadOptIntTruncField(env, t, arg_slot, "microsecond", 0, mut dummy) else { return none }
        ms := ReadOptIntTruncField(env, t, arg_slot, "millisecond", 0, mut dummy) else { return none }
        minute := ReadOptIntTruncField(env, t, arg_slot, "minute", 0, mut dummy) else { return none }
        var month_def := false
        month_raw := ReadOptIntTruncField(env, t, arg_slot, "month", 0, mut month_def) else { return none }
        mc_opt := ReadMonthCodeProp(env, t, arg_slot) else { return none }
        ns := ReadOptIntTruncField(env, t, arg_slot, "nanosecond", 0, mut dummy) else { return none }
        second := ReadOptIntTruncField(env, t, arg_slot, "second", 0, mut dummy) else { return none }
        var year_def := false
        year := ReadOptIntTruncField(env, t, arg_slot, "year", 0, mut year_def) else { return none }
        // Type/required validation BEFORE range validation (`CalendarResolveFields`).
        if !day_def {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Missing required 'day' property")
            return none
        }
        if !year_def {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Missing required 'year' property")
            return none
        }
        if !month_def && mc_opt.IsNone() {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Missing month or monthCode")
            return none
        }
        overflow := if has_opts {
            GetTemporalOverflowOption(env, t, opts_slot) else { return none }
        } else {
            TemporalOverflow.Constrain
        }
        if day <= 0 {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Temporal 'day' must be > 0")
            return none
        }
        if month_def && month_raw <= 0 {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Temporal 'month' must be > 0")
            return none
        }
        month_opt: ?i64 = if month_def { some(month_raw) } else { none }
        month := ResolveMonthAndMonthCode(env, month_opt, mc_opt) else { return none }
        iso_d := RegulateISODate(year, month, day, overflow) else {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Temporal.PlainDateTime date out of range")
            return none
        }
        iso_t := RegulateTime(hour, minute, second, ms, us, ns, overflow) else {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Temporal.PlainDateTime time out of range")
            return none
        }
        res_dt := ISODateTime(date: iso_d, time: iso_t)
        if !ISODateTimeWithinLimits(res_dt) {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Temporal.PlainDateTime out of representable range")
            return none
        }
        return some((dt: res_dt, calendar: cal))
    }
    if word.IsString(item) {
        b := StringWordBytes(env, item) else {
            _ = runtime.InternalIn(env)
            return none
        }
        res_dt := ParseTemporalPlainDateTimeString(b) else {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Invalid Temporal.PlainDateTime ISO string")
            return none
        }
        if has_opts {
            _ = GetTemporalOverflowOption(env, t, opts_slot) else { return none }
        }
        return some((dt: res_dt, calendar: TemporalCalendarId.Iso8601))
    }
    _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Temporal.PlainDateTime expects a PlainDateTime, object, or ISO string")
    return none
}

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

ParseOffsetWord(env: mut runtime.Env, w: word.Value): ?(ns: i64, subminute: bool) {
    if !word.IsString(w) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Temporal offset must be a string")
        return none
    }
    b := StringWordBytes(env, w) else {
        _ = runtime.InternalIn(env)
        return none
    }
    off := ParseOffsetString(b) else {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Invalid Temporal offset string")
        return none
    }
    return some(off)
}

/// Parses an optional `offset` field via `ToPrimitive(..., string)` + `ParseOffsetString` (`TypeError` if non-string, `RangeError` if invalid syntax).
export ToOffsetString(env: mut runtime.Env, raw: word.Value): ?(ns: i64, subminute: bool) {
    if !word.IsObject(raw) {
        return ParseOffsetWord(env, raw)
    }
    prim := runtime.ToPrimitive(env, raw, runtime.Hint.String)
    if word.IsSentinel(prim) {
        return none
    }
    return ParseOffsetWord(env, prim)
}

/// Struct carrying resolved `ToRelativeTemporalObject` result (`None`, `Plain`, or `Zoned`).
export struct RelativeTemporalResult {
    export kind: RelativeToKind
    export dt: ISODateTime
    export epoch_ns: num.I128
    export tz: TimeZoneInfo
}

// Temporal 13.44 ToRelativeTemporalObject (sec-temporal-torelativetemporalobject)
/// Reads and coerces `"relativeTo"` from `t[opts_slot]` using `t[rel_slot]` for GC rooting.
export ToRelativeTemporalObject(env: mut runtime.Env, t: &runtime.Temps, opts_slot: u64, rel_slot: u64): ?RelativeTemporalResult {
    zero_dt := ISODateTime(date: ISODate(year: 1970, month: 1, day: 1), time: MidnightTimeRecord())
    utc_tz := MakeUtcTimeZoneInfo()
    raw := GetOptionProperty(env, t, opts_slot, "relativeTo")
    if word.IsSentinel(raw) {
        return none
    }
    if word.IsUndefined(raw) {
        return some(RelativeTemporalResult(kind: RelativeToKind.None, dt: zero_dt, epoch_ns: num.I128Zero, tz: utc_tz))
    }
    t.Store(mut *env.vs, rel_slot, raw)
    if word.IsObject(raw) {
        if IsTemporalPlainDate(env, t.Load(&*env.vs, rel_slot)) {
            pd := RequireTemporalPlainDate(env, t.Load(&*env.vs, rel_slot)) else { return none }
            return some(RelativeTemporalResult(kind: RelativeToKind.Plain, dt: ISODateTime(date: pd.date, time: MidnightTimeRecord()), epoch_ns: num.I128Zero, tz: utc_tz))
        }
        if IsTemporalPlainDateTime(env, t.Load(&*env.vs, rel_slot)) {
            pdt := RequireTemporalPlainDateTime(env, t.Load(&*env.vs, rel_slot)) else { return none }
            return some(RelativeTemporalResult(kind: RelativeToKind.Plain, dt: pdt.dt, epoch_ns: num.I128Zero, tz: utc_tz))
        }
        if IsTemporalZonedDateTime(env, t.Load(&*env.vs, rel_slot)) {
            zdt := RequireTemporalZonedDateTime(env, t.Load(&*env.vs, rel_slot)) else { return none }
            off_ns := GetTimeZoneOffsetNanoseconds(&zdt.tz, zdt.epoch_ns) else {
                _ = runtime.InternalIn(env)
                return none
            }
            dt := GetISODateTimeFor(zdt.epoch_ns, off_ns) else {
                _ = runtime.InternalIn(env)
                return none
            }
            return some(RelativeTemporalResult(kind: RelativeToKind.Zoned, dt: dt, epoch_ns: zdt.epoch_ns, tz: zdt.tz))
        }
        // Alphabetical reads: calendar, day, hour, microsecond, millisecond, minute, month, monthCode, nanosecond, offset, second, timeZone, year.
        _ = ReadCalendarProp(env, t, rel_slot) else { return none }
        var day_def := false
        day := ReadOptIntTruncField(env, t, rel_slot, "day", 0, mut day_def) else { return none }
        var dummy := false
        hour := ReadOptIntTruncField(env, t, rel_slot, "hour", 0, mut dummy) else { return none }
        us := ReadOptIntTruncField(env, t, rel_slot, "microsecond", 0, mut dummy) else { return none }
        ms := ReadOptIntTruncField(env, t, rel_slot, "millisecond", 0, mut dummy) else { return none }
        minute := ReadOptIntTruncField(env, t, rel_slot, "minute", 0, mut dummy) else { return none }
        var month_def := false
        month_raw := ReadOptIntTruncField(env, t, rel_slot, "month", 0, mut month_def) else { return none }
        mc_opt := ReadMonthCodeProp(env, t, rel_slot) else { return none }
        ns := ReadOptIntTruncField(env, t, rel_slot, "nanosecond", 0, mut dummy) else { return none }
        off_raw := GetOptionProperty(env, t, rel_slot, "offset")
        if word.IsSentinel(off_raw) {
            return none
        }
        var has_off := false
        var off_ns: i64 = 0
        var off_sub := false
        if !word.IsUndefined(off_raw) {
            parsed_off := ToOffsetString(env, off_raw) else { return none }
            has_off = true
            off_ns = parsed_off.ns
            off_sub = parsed_off.subminute
        }
        second := ReadOptIntTruncField(env, t, rel_slot, "second", 0, mut dummy) else { return none }
        tz_raw := GetOptionProperty(env, t, rel_slot, "timeZone")
        if word.IsSentinel(tz_raw) {
            return none
        }
        has_tz_prop := !word.IsUndefined(tz_raw)
        var tz_val := utc_tz
        if has_tz_prop {
            tz_val = ToTemporalTimeZoneIdentifier(env, tz_raw) else { return none }
        }
        var year_def := false
        year := ReadOptIntTruncField(env, t, rel_slot, "year", 0, mut year_def) else { return none }
        if !day_def {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "relativeTo object missing 'day'")
            return none
        }
        if !year_def {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "relativeTo object missing 'year'")
            return none
        }
        if !month_def && mc_opt.IsNone() {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Missing month or monthCode")
            return none
        }
        if day <= 0 {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "relativeTo 'day' must be > 0")
            return none
        }
        if month_def && month_raw <= 0 {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "relativeTo 'month' must be > 0")
            return none
        }
        month_opt: ?i64 = if month_def { some(month_raw) } else { none }
        month := ResolveMonthAndMonthCode(env, month_opt, mc_opt) else { return none }
        iso_d := RegulateISODate(year, month, day, TemporalOverflow.Constrain) else {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "relativeTo date out of range")
            return none
        }
        iso_t := RegulateTime(hour, minute, second, ms, us, ns, TemporalOverflow.Constrain) else {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "relativeTo time out of range")
            return none
        }
        res_dt := ISODateTime(date: iso_d, time: iso_t)
        if !ISODateWithinLimits(iso_d) {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "relativeTo date out of representable range")
            return none
        }
        if has_tz_prop {
            off_beh := if has_off { OffsetBehavior.Option } else { OffsetBehavior.Wall }
            match_beh := if off_sub { OffsetMatchBehavior.Exact } else { OffsetMatchBehavior.Minutes }
            ep := InterpretISODateTimeOffset(res_dt, off_beh, off_ns, match_beh, &tz_val, TemporalDisambiguation.Compatible, TemporalOffsetOption.Reject) else {
                _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "relativeTo offset or epoch nanoseconds invalid")
                return none
            }
            actual_off := GetTimeZoneOffsetNanoseconds(&tz_val, ep) else {
                _ = runtime.InternalIn(env)
                return none
            }
            actual_dt := GetISODateTimeFor(ep, actual_off) else {
                _ = runtime.InternalIn(env)
                return none
            }
            return some(RelativeTemporalResult(kind: RelativeToKind.Zoned, dt: actual_dt, epoch_ns: ep, tz: tz_val))
        }
        return some(RelativeTemporalResult(kind: RelativeToKind.Plain, dt: res_dt, epoch_ns: num.I128Zero, tz: utc_tz))
    }
    if word.IsString(raw) {
        b := StringWordBytes(env, raw) else {
            _ = runtime.InternalIn(env)
            return none
        }
        parsed := ParseDateTimeCore(b, true) else {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Invalid relativeTo ISO string")
            return none
        }
        if parsed.has_cal && !parsed.cal_is_iso {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Unsupported calendar in relativeTo")
            return none
        }
        if parsed.has_tz {
            off_beh := if parsed.has_z { OffsetBehavior.ExactZ } else if parsed.has_offset { OffsetBehavior.Option } else { OffsetBehavior.Wall }
            match_beh := if parsed.offset_has_subminute { OffsetMatchBehavior.Exact } else { OffsetMatchBehavior.Minutes }
            ep := InterpretISODateTimeOffset(parsed.dt, off_beh, parsed.offset_ns, match_beh, &parsed.tz, TemporalDisambiguation.Compatible, TemporalOffsetOption.Reject) else {
                _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "relativeTo string offset or epoch nanoseconds invalid")
                return none
            }
            actual_off := GetTimeZoneOffsetNanoseconds(&parsed.tz, ep) else {
                _ = runtime.InternalIn(env)
                return none
            }
            actual_dt := GetISODateTimeFor(ep, actual_off) else {
                _ = runtime.InternalIn(env)
                return none
            }
            return some(RelativeTemporalResult(kind: RelativeToKind.Zoned, dt: actual_dt, epoch_ns: ep, tz: parsed.tz))
        }
        if parsed.has_z {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "UTC designator 'Z' not allowed in plain relativeTo string")
            return none
        }
        if !ISODateWithinLimits(parsed.dt.date) {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "relativeTo date out of representable range")
            return none
        }
        return some(RelativeTemporalResult(kind: RelativeToKind.Plain, dt: parsed.dt, epoch_ns: num.I128Zero, tz: utc_tz))
    }
    _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "relativeTo must be a Temporal object, plain object, string, or undefined")
    return none
}

// --- Temporal.PlainYearMonth state & coercion ---

/// Returns `true` iff `v` has `[[InitializedTemporalYearMonth]]`.
export IsTemporalPlainYearMonth(env: mut runtime.Env, v: word.Value): bool {
    return IsTemporalWithMagic(env, v, MagicTemporalPlainYearMonth)
}

/// Extracts `(date, calendar)` from `this` (`Temporal.PlainYearMonth`), else throws `TypeError` and returns `none`.
export RequireTemporalPlainYearMonth(env: mut runtime.Env, this: word.Value): ?(date: ISODate, calendar: TemporalCalendarId) {
    if !word.IsObject(this) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Method called on incompatible receiver (expected Temporal.PlainYearMonth)")
        return none
    }
    idx := word.RefIndex(this)
    var h := runtime.HeapOf(mut *env.s)
    if env.ss.GetShape(h.ShapeId(idx)).instance_type != InstantInstanceType || h.LoadValue(idx, InstantCellBytes, OffInstantTag) != MagicTemporalPlainYearMonth {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Method called on incompatible receiver (expected Temporal.PlainYearMonth)")
        return none
    }
    packed := h.LoadU32(idx, InstantCellBytes, OffInstantAux32)
    return some((date: UnpackISODate(packed), calendar: TemporalCalendarId.Iso8601))
}

// Temporal 9.5.5 CreateTemporalYearMonth (sec-temporal-createtemporalyearmonth)
/// Allocates a `Temporal.PlainYearMonth` holding `iso_date` and `calendar`, rooting in `t[proto_slot]` and `t[aux_slot]`.
export CreateTemporalPlainYearMonth(
    env: mut runtime.Env,
    t: &runtime.Temps,
    iso_date: ISODate,
    calendar: TemporalCalendarId,
    new_target_word: word.Value,
    proto_slot: u64,
    aux_slot: u64,
): word.Value {
    _ = calendar
    if !IsValidISODate(iso_date.year, iso_date.month, iso_date.day) || !ISOYearMonthWithinLimits(iso_date.year, iso_date.month) {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Temporal.PlainYearMonth out of range")
    }
    if !ResolvePrototypeIntoSlot(env, t, realm.IntrinsicId.TemporalPlainYearMonthProto, new_target_word, proto_slot) {
        return word.Exc
    }
    cal_w := string.NamedString(env, CalendarIdIso8601)
    if word.IsSentinel(cal_w) {
        return cal_w
    }
    t.Store(mut *env.vs, aux_slot, cal_w)
    pk := TemporalRootProtoShapeKey(env, t, proto_slot, realm.IntrinsicId.TemporalPlainYearMonthProto) else {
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
    rooted_cal := t.Load(&*env.vs, aux_slot)
    if !h.StoreRaw64(o.idx, o.size, OffInstantTag, MagicTemporalPlainYearMonth) || !h.InitValue(o.idx, o.size, OffInstantNsVal, rooted_cal) || !h.StoreRaw32(o.idx, o.size, OffInstantRef, 0) || !h.StoreRaw32(o.idx, o.size, OffInstantAux32, PackISODate(iso_date)) {
        return runtime.InternalIn(env)
    }
    return word.EncodeObjectUnchecked(o.idx)
}

// Temporal 9.5.2 ToTemporalYearMonth (sec-temporal-totemporalyearmonth)
/// Coerces `t[arg_slot]` (`PlainYearMonth`, Object bag, or ISO String) into `(ISODate, calendar)`.
export ToTemporalYearMonth(env: mut runtime.Env, t: &runtime.Temps, arg_slot: u64, opts_slot: u64, has_opts: bool): ?(date: ISODate, calendar: TemporalCalendarId) {
    item := t.Load(&*env.vs, arg_slot)
    if word.IsObject(item) {
        if IsTemporalPlainYearMonth(env, t.Load(&*env.vs, arg_slot)) {
            if has_opts {
                _ = GetTemporalOverflowOption(env, t, opts_slot) else { return none }
            }
            return RequireTemporalPlainYearMonth(env, t.Load(&*env.vs, arg_slot))
        }
        // Alphabetical property reads: calendar, month, monthCode, year.
        cal := ReadCalendarProp(env, t, arg_slot) else { return none }
        var month_def := false
        month_raw := ReadOptIntTruncField(env, t, arg_slot, "month", 0, mut month_def) else { return none }
        mc_opt := ReadMonthCodeProp(env, t, arg_slot) else { return none }
        var year_def := false
        year := ReadOptIntTruncField(env, t, arg_slot, "year", 0, mut year_def) else { return none }
        if !year_def {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Missing required 'year' property")
            return none
        }
        if !month_def && mc_opt.IsNone() {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Missing month or monthCode")
            return none
        }
        overflow := if has_opts {
            GetTemporalOverflowOption(env, t, opts_slot) else { return none }
        } else {
            TemporalOverflow.Constrain
        }
        if month_def && month_raw <= 0 {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Temporal 'month' must be > 0")
            return none
        }
        month_opt: ?i64 = if month_def { some(month_raw) } else { none }
        month := ResolveMonthAndMonthCode(env, month_opt, mc_opt) else { return none }
        iso := RegulateISODate(year, month, 1, overflow) else {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Temporal.PlainYearMonth fields out of range")
            return none
        }
        if !ISOYearMonthWithinLimits(iso.year, iso.month) {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Temporal.PlainYearMonth out of representable range")
            return none
        }
        return some((date: iso, calendar: cal))
    }
    if word.IsString(item) {
        b := StringWordBytes(env, item) else {
            _ = runtime.InternalIn(env)
            return none
        }
        iso := ParseTemporalYearMonthString(b) else {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Invalid Temporal.PlainYearMonth ISO string")
            return none
        }
        if has_opts {
            _ = GetTemporalOverflowOption(env, t, opts_slot) else { return none }
        }
        return some((date: iso, calendar: TemporalCalendarId.Iso8601))
    }
    _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Temporal.PlainYearMonth expects a PlainYearMonth, object, or ISO string")
    return none
}

// --- Temporal.PlainMonthDay state & coercion ---

/// Returns `true` iff `v` has `[[InitializedTemporalMonthDay]]`.
export IsTemporalPlainMonthDay(env: mut runtime.Env, v: word.Value): bool {
    return IsTemporalWithMagic(env, v, MagicTemporalPlainMonthDay)
}

/// Extracts `(date, calendar)` from `this` (`Temporal.PlainMonthDay`), else throws `TypeError` and returns `none`.
export RequireTemporalPlainMonthDay(env: mut runtime.Env, this: word.Value): ?(date: ISODate, calendar: TemporalCalendarId) {
    if !word.IsObject(this) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Method called on incompatible receiver (expected Temporal.PlainMonthDay)")
        return none
    }
    idx := word.RefIndex(this)
    var h := runtime.HeapOf(mut *env.s)
    if env.ss.GetShape(h.ShapeId(idx)).instance_type != InstantInstanceType || h.LoadValue(idx, InstantCellBytes, OffInstantTag) != MagicTemporalPlainMonthDay {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Method called on incompatible receiver (expected Temporal.PlainMonthDay)")
        return none
    }
    packed := h.LoadU32(idx, InstantCellBytes, OffInstantAux32)
    return some((date: UnpackISODate(packed), calendar: TemporalCalendarId.Iso8601))
}

// Temporal 10.5.3 CreateTemporalMonthDay (sec-temporal-createtemporalmonthday)
/// Allocates a `Temporal.PlainMonthDay` holding `iso_date` and `calendar`, rooting in `t[proto_slot]` and `t[aux_slot]`.
export CreateTemporalPlainMonthDay(
    env: mut runtime.Env,
    t: &runtime.Temps,
    iso_date: ISODate,
    calendar: TemporalCalendarId,
    new_target_word: word.Value,
    proto_slot: u64,
    aux_slot: u64,
): word.Value {
    _ = calendar
    if !IsValidISODate(iso_date.year, iso_date.month, iso_date.day) || !ISODateWithinLimits(iso_date) {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Temporal.PlainMonthDay out of range")
    }
    if !ResolvePrototypeIntoSlot(env, t, realm.IntrinsicId.TemporalPlainMonthDayProto, new_target_word, proto_slot) {
        return word.Exc
    }
    cal_w := string.NamedString(env, CalendarIdIso8601)
    if word.IsSentinel(cal_w) {
        return cal_w
    }
    t.Store(mut *env.vs, aux_slot, cal_w)
    pk := TemporalRootProtoShapeKey(env, t, proto_slot, realm.IntrinsicId.TemporalPlainMonthDayProto) else {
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
    rooted_cal := t.Load(&*env.vs, aux_slot)
    if !h.StoreRaw64(o.idx, o.size, OffInstantTag, MagicTemporalPlainMonthDay) || !h.InitValue(o.idx, o.size, OffInstantNsVal, rooted_cal) || !h.StoreRaw32(o.idx, o.size, OffInstantRef, 0) || !h.StoreRaw32(o.idx, o.size, OffInstantAux32, PackISODate(iso_date)) {
        return runtime.InternalIn(env)
    }
    return word.EncodeObjectUnchecked(o.idx)
}

// Temporal 10.5.2 ToTemporalMonthDay (sec-temporal-totemporalmonthday)
/// Coerces `t[arg_slot]` (`PlainMonthDay`, Object bag, or ISO String) into `(ISODate, calendar)`.
export ToTemporalMonthDay(env: mut runtime.Env, t: &runtime.Temps, arg_slot: u64, opts_slot: u64, has_opts: bool): ?(date: ISODate, calendar: TemporalCalendarId) {
    item := t.Load(&*env.vs, arg_slot)
    if word.IsObject(item) {
        if IsTemporalPlainMonthDay(env, t.Load(&*env.vs, arg_slot)) {
            if has_opts {
                _ = GetTemporalOverflowOption(env, t, opts_slot) else { return none }
            }
            return RequireTemporalPlainMonthDay(env, t.Load(&*env.vs, arg_slot))
        }
        // Alphabetical property reads: calendar, day, month, monthCode, year.
        cal := ReadCalendarProp(env, t, arg_slot) else { return none }
        var day_def := false
        day := ReadOptIntTruncField(env, t, arg_slot, "day", 0, mut day_def) else { return none }
        var month_def := false
        month_raw := ReadOptIntTruncField(env, t, arg_slot, "month", 0, mut month_def) else { return none }
        mc_opt := ReadMonthCodeProp(env, t, arg_slot) else { return none }
        var year_def := false
        year_raw := ReadOptIntTruncField(env, t, arg_slot, "year", 1972, mut year_def) else { return none }
        if !day_def {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Missing required 'day' property")
            return none
        }
        if !month_def && mc_opt.IsNone() {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Missing month or monthCode")
            return none
        }
        overflow := if has_opts {
            GetTemporalOverflowOption(env, t, opts_slot) else { return none }
        } else {
            TemporalOverflow.Constrain
        }
        if day <= 0 {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Temporal 'day' must be > 0")
            return none
        }
        if month_def && month_raw <= 0 {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Temporal 'month' must be > 0")
            return none
        }
        month_opt: ?i64 = if month_def { some(month_raw) } else { none }
        month := ResolveMonthAndMonthCode(env, month_opt, mc_opt) else { return none }
        reg := RegulateISODate(year_raw, month, day, overflow) else {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Temporal.PlainMonthDay fields out of range")
            return none
        }
        return some((date: ISODate(year: 1972, month: reg.month, day: reg.day), calendar: cal))
    }
    if word.IsString(item) {
        b := StringWordBytes(env, item) else {
            _ = runtime.InternalIn(env)
            return none
        }
        iso := ParseTemporalMonthDayString(b) else {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Invalid Temporal.PlainMonthDay ISO string")
            return none
        }
        if has_opts {
            _ = GetTemporalOverflowOption(env, t, opts_slot) else { return none }
        }
        return some((date: iso, calendar: TemporalCalendarId.Iso8601))
    }
    _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Temporal.PlainMonthDay expects a PlainMonthDay, object, or ISO string")
    return none
}

// --- Temporal.ZonedDateTime state & coercion ---

const ZdtStateSlots: u32 = 2
const ZdtSlotTimeZone: u32 = 0
const ZdtSlotCalendar: u32 = 1

/// Returns `true` iff `v` has `[[InitializedTemporalZonedDateTime]]`.
export IsTemporalZonedDateTime(env: mut runtime.Env, v: word.Value): bool {
    return IsTemporalWithMagic(env, v, MagicTemporalZonedDateTime)
}

/// If `v` has `[[InitializedTemporalZonedDateTime]]`, returns its `TimeZoneInfo`, else `none` without throwing.
export TryGetZonedDateTimeTimeZone(env: mut runtime.Env, v: word.Value): ?TimeZoneInfo {
    if !word.IsObject(v) {
        return none
    }
    idx := word.RefIndex(v)
    var h := runtime.HeapOf(mut *env.s)
    if env.ss.GetShape(h.ShapeId(idx)).instance_type != InstantInstanceType || h.LoadValue(idx, InstantCellBytes, OffInstantTag) != MagicTemporalZonedDateTime {
        return none
    }
    state_idx := h.LoadU32(idx, InstantCellBytes, OffInstantRef)
    state_size := cell.OverflowCellSize(ZdtStateSlots)
    tz_word := h.LoadValue(state_idx, state_size, cell.OverflowSlotOffset(ZdtSlotTimeZone))
    tz_bytes := StringWordBytes(env, tz_word) else { return none }
    return ParseTemporalTimeZoneString(tz_bytes)
}

/// Extracts `(epoch_ns, tz, calendar)` from `this` (`Temporal.ZonedDateTime`), else throws `TypeError` and returns `none`.
export RequireTemporalZonedDateTime(env: mut runtime.Env, this: word.Value): ?(epoch_ns: num.I128, tz: TimeZoneInfo, calendar: TemporalCalendarId) {
    if !word.IsObject(this) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Method called on incompatible receiver (expected Temporal.ZonedDateTime)")
        return none
    }
    idx := word.RefIndex(this)
    var h := runtime.HeapOf(mut *env.s)
    if env.ss.GetShape(h.ShapeId(idx)).instance_type != InstantInstanceType || h.LoadValue(idx, InstantCellBytes, OffInstantTag) != MagicTemporalZonedDateTime {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Method called on incompatible receiver (expected Temporal.ZonedDateTime)")
        return none
    }
    bi_word := h.LoadValue(idx, InstantCellBytes, OffInstantNsVal)
    state_idx := h.LoadU32(idx, InstantCellBytes, OffInstantRef)
    state_size := cell.OverflowCellSize(ZdtStateSlots)
    tz_word := h.LoadValue(state_idx, state_size, cell.OverflowSlotOffset(ZdtSlotTimeZone))
    epoch_ns := BigIntWordToI128(&*env, bi_word) else {
        _ = runtime.InternalIn(env)
        return none
    }
    tz_bytes := StringWordBytes(env, tz_word) else {
        _ = runtime.InternalIn(env)
        return none
    }
    tz := ParseTemporalTimeZoneString(tz_bytes) else {
        _ = runtime.InternalIn(env)
        return none
    }
    return some((epoch_ns: epoch_ns, tz: tz, calendar: TemporalCalendarId.Iso8601))
}

/// Allocates a canonical JS String word for `TimeZoneInfo` (`tz.name` or `[+-]HH:MM`).
export TimeZoneStringWord(env: mut runtime.Env, tz: &TimeZoneInfo): word.Value {
    if tz.is_offset {
        buf := FormatOffsetTimeZoneIdentifier(tz.offset_ns)
        return string.NewString(env, &buf)
    }
    return string.NewString(env, TimeZoneName(tz).AsBytes())
}

AllocZdtShell(env: mut runtime.Env, t: &runtime.Temps, sid: u32, proto_slot: u64, bi_slot: u64): bool {
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    o := closure.NewObjectCell(mut h, sid, &rec, elements.KindPackedInt32, &closure.NoSlots) else {
        return false
    }
    rooted_bi := t.Load(&*env.vs, bi_slot)
    if !h.StoreRaw64(o.idx, o.size, OffInstantTag, MagicTemporalZonedDateTime) || !h.InitValue(o.idx, o.size, OffInstantNsVal, rooted_bi) || !h.StoreRaw32(o.idx, o.size, OffInstantRef, 0) || !h.StoreRaw32(o.idx, o.size, OffInstantAux32, 0) {
        return false
    }
    t.Store(mut *env.vs, proto_slot, word.EncodeObjectUnchecked(o.idx))
    return true
}

// Temporal 6.5.3 CreateTemporalZonedDateTime (sec-temporal-createtemporalzoneddatetime)
/// Allocates a `Temporal.ZonedDateTime` holding `(epoch_ns, tz, calendar)` using `t[proto_slot]`, `t[aux_slot]`, `t[bi_slot]` rooted across allocations.
export CreateTemporalZonedDateTime(
    env: mut runtime.Env,
    t: &runtime.Temps,
    epoch_ns: num.I128,
    tz: &TimeZoneInfo,
    calendar: TemporalCalendarId,
    new_target_word: word.Value,
    proto_slot: u64,
    aux_slot: u64,
    bi_slot: u64,
): word.Value {
    _ = calendar
    if !IsValidEpochNanoseconds(epoch_ns) {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Temporal.ZonedDateTime epochNanoseconds out of range")
    }
    if !ResolvePrototypeIntoSlot(env, t, realm.IntrinsicId.TemporalZonedDateTimeProto, new_target_word, proto_slot) {
        return word.Exc
    }
    bi := I128ToBigIntWord(env, epoch_ns)
    if word.IsSentinel(bi) {
        return bi
    }
    t.Store(mut *env.vs, bi_slot, bi)
    tz_w := TimeZoneStringWord(env, tz)
    if word.IsSentinel(tz_w) {
        return tz_w
    }
    t.Store(mut *env.vs, aux_slot, tz_w)

    pk := TemporalRootProtoShapeKey(env, t, proto_slot, realm.IntrinsicId.TemporalZonedDateTimeProto) else {
        return runtime.InternalIn(env)
    }
    owner_agent := if pk.owner != 0 { env.agent } else { none }
    sid := env.ss.GetOrCreateRootShape(owner_agent, shape.MakeRootShapeKey(InstantInstanceType, pk.key, 0, 3, env.realm.Subspace(), pk.owner)) else {
        return runtime.InternalIn(env)
    }
    if !AllocZdtShell(env, t, sid, proto_slot, bi_slot) {
        return runtime.InternalIn(env)
    }

    cal_w := string.NamedString(env, CalendarIdIso8601)
    if word.IsSentinel(cal_w) {
        return cal_w
    }
    t.Store(mut *env.vs, bi_slot, cal_w)

    var h2 := runtime.HeapOf(mut *env.s)
    state_size := cell.OverflowCellSize(ZdtStateSlots)
    state_idx := h2.Alloc(state_size, cell.InternalShapeOverflowStore, 0) else {
        return runtime.InternalIn(env)
    }
    if !h2.StoreRaw32(state_idx, state_size, cell.OffOverflowHash, 0) || !h2.StoreRaw32(state_idx, state_size, cell.OffOverflowCap, ZdtStateSlots) {
        return runtime.InternalIn(env)
    }
    if !h2.InitValue(state_idx, state_size, cell.OverflowSlotOffset(ZdtSlotTimeZone), t.Load(&*env.vs, aux_slot)) || !h2.InitValue(state_idx, state_size, cell.OverflowSlotOffset(ZdtSlotCalendar), t.Load(&*env.vs, bi_slot)) {
        return runtime.InternalIn(env)
    }
    shell_idx := word.RefIndex(t.Load(&*env.vs, proto_slot))
    if !h2.StoreRef32(shell_idx, InstantCellBytes, OffInstantRef, state_idx) {
        return runtime.InternalIn(env)
    }
    return t.Load(&*env.vs, proto_slot)
}

// Temporal 6.5.2 ToTemporalZonedDateTime (sec-temporal-totemporalzoneddatetime)
/// Coerces `t[arg_slot]` (`ZonedDateTime`, Object bag, or zoned ISO String) into `(epoch_ns, tz, calendar)`.
export ToTemporalZonedDateTime(env: mut runtime.Env, t: &runtime.Temps, arg_slot: u64, opts_slot: u64, has_opts: bool): ?(epoch_ns: num.I128, tz: TimeZoneInfo, calendar: TemporalCalendarId) {
    item := t.Load(&*env.vs, arg_slot)
    if word.IsObject(item) {
        if IsTemporalZonedDateTime(env, t.Load(&*env.vs, arg_slot)) {
            if has_opts {
                _ = GetTemporalDisambiguationOption(env, t, opts_slot) else { return none }
                _ = GetTemporalOffsetOption(env, t, opts_slot, TemporalOffsetOption.Reject) else { return none }
                _ = GetTemporalOverflowOption(env, t, opts_slot) else { return none }
            }
            return RequireTemporalZonedDateTime(env, t.Load(&*env.vs, arg_slot))
        }
        // Alphabetical reads: calendar, day, hour, microsecond, millisecond, minute, month, monthCode, nanosecond, offset, second, timeZone, year.
        cal := ReadCalendarProp(env, t, arg_slot) else { return none }
        var day_def := false
        day := ReadOptIntTruncField(env, t, arg_slot, "day", 0, mut day_def) else { return none }
        var dummy := false
        hour := ReadOptIntTruncField(env, t, arg_slot, "hour", 0, mut dummy) else { return none }
        us := ReadOptIntTruncField(env, t, arg_slot, "microsecond", 0, mut dummy) else { return none }
        ms := ReadOptIntTruncField(env, t, arg_slot, "millisecond", 0, mut dummy) else { return none }
        minute := ReadOptIntTruncField(env, t, arg_slot, "minute", 0, mut dummy) else { return none }
        var month_def := false
        month_raw := ReadOptIntTruncField(env, t, arg_slot, "month", 0, mut month_def) else { return none }
        mc_opt := ReadMonthCodeProp(env, t, arg_slot) else { return none }
        ns := ReadOptIntTruncField(env, t, arg_slot, "nanosecond", 0, mut dummy) else { return none }
        off_raw := GetOptionProperty(env, t, arg_slot, "offset")
        if word.IsSentinel(off_raw) {
            return none
        }
        var has_off := false
        var off_ns: i64 = 0
        var off_sub := false
        if !word.IsUndefined(off_raw) {
            parsed_off := ToOffsetString(env, off_raw) else { return none }
            has_off = true
            off_ns = parsed_off.ns
            off_sub = parsed_off.subminute
        }
        second := ReadOptIntTruncField(env, t, arg_slot, "second", 0, mut dummy) else { return none }
        tz_raw := GetOptionProperty(env, t, arg_slot, "timeZone")
        if word.IsSentinel(tz_raw) {
            return none
        }
        tz := ToTemporalTimeZoneIdentifier(env, tz_raw) else { return none }
        var year_def := false
        year := ReadOptIntTruncField(env, t, arg_slot, "year", 0, mut year_def) else { return none }

        if !day_def {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Missing required 'day' property")
            return none
        }
        if !year_def {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Missing required 'year' property")
            return none
        }
        if !month_def && mc_opt.IsNone() {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Missing month or monthCode")
            return none
        }
        var disambig := TemporalDisambiguation.Compatible
        var off_opt := TemporalOffsetOption.Reject
        var overflow := TemporalOverflow.Constrain
        if has_opts {
            disambig = GetTemporalDisambiguationOption(env, t, opts_slot) else { return none }
            off_opt = GetTemporalOffsetOption(env, t, opts_slot, TemporalOffsetOption.Reject) else { return none }
            overflow = GetTemporalOverflowOption(env, t, opts_slot) else { return none }
        }
        if day <= 0 {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Temporal 'day' must be > 0")
            return none
        }
        if month_def && month_raw <= 0 {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Temporal 'month' must be > 0")
            return none
        }
        month_opt: ?i64 = if month_def { some(month_raw) } else { none }
        month := ResolveMonthAndMonthCode(env, month_opt, mc_opt) else { return none }
        iso_d := RegulateISODate(year, month, day, overflow) else {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Temporal.ZonedDateTime date out of range")
            return none
        }
        iso_t := RegulateTime(hour, minute, second, ms, us, ns, overflow) else {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Temporal.ZonedDateTime time out of range")
            return none
        }
        dt := ISODateTime(date: iso_d, time: iso_t)
        off_beh := if has_off { OffsetBehavior.Option } else { OffsetBehavior.Wall }
        match_beh := if off_sub { OffsetMatchBehavior.Exact } else { OffsetMatchBehavior.Minutes }
        epoch_ns := InterpretISODateTimeOffset(dt, off_beh, off_ns, match_beh, &tz, disambig, off_opt) else {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Temporal.ZonedDateTime offset, disambiguation, or epoch nanoseconds invalid")
            return none
        }
        return some((epoch_ns: epoch_ns, tz: tz, calendar: cal))
    }
    if word.IsString(item) {
        b := StringWordBytes(env, item) else {
            _ = runtime.InternalIn(env)
            return none
        }
        parsed := ParseTemporalZonedDateTimeString(b) else {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Invalid Temporal.ZonedDateTime ISO string")
            return none
        }
        var disambig := TemporalDisambiguation.Compatible
        var off_opt := TemporalOffsetOption.Reject
        if has_opts {
            disambig = GetTemporalDisambiguationOption(env, t, opts_slot) else { return none }
            off_opt = GetTemporalOffsetOption(env, t, opts_slot, TemporalOffsetOption.Reject) else { return none }
            _ = GetTemporalOverflowOption(env, t, opts_slot) else { return none }
        }
        off_beh := if parsed.has_z { OffsetBehavior.ExactZ } else if parsed.has_offset { OffsetBehavior.Option } else { OffsetBehavior.Wall }
        match_beh := if parsed.offset_has_subminute { OffsetMatchBehavior.Exact } else { OffsetMatchBehavior.Minutes }
        epoch_ns := InterpretISODateTimeOffset(parsed.dt, off_beh, parsed.offset_ns, match_beh, &parsed.tz, disambig, off_opt) else {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Temporal.ZonedDateTime string offset, disambiguation, or epoch nanoseconds invalid")
            return none
        }
        return some((epoch_ns: epoch_ns, tz: parsed.tz, calendar: TemporalCalendarId.Iso8601))
    }
    _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Temporal.ZonedDateTime expects a ZonedDateTime, object, or ISO string")
    return none
}
