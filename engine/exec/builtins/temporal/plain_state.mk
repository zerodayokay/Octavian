// Why: Plain values share ISO field coercion and representation limits.
// What: PlainTime, PlainDate, PlainDateTime, PlainYearMonth and PlainMonthDay state.
// How: Read fields in observable order, then apply the requested overflow policy.

import builtins.string
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.realm
import oct_object.shape
import runtime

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
