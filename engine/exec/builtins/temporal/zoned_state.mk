// Why: A local date and a zoned instant require distinct interpretation of offsets.
// What: Temporal relativeTo conversions and ZonedDateTime state.
// How: Preserve either a calendar date or an instant with its zone, and validate the
// original wall time before applying a supplied offset when the algorithm requires it.

import builtins.string
import oct_base.num
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.realm
import oct_object.shape
import runtime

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

// A plain relativeTo supplies only its calendar date, even if the
// original value has a time. A zoned value supplies an exact instant.
enum RelativeTo {
    None
    Plain(date: ISODate)
    Zoned(epoch: num.I128, zone: TimeZoneInfo)
}

// Temporal 13 GetTemporalRelativeToOption (sec-temporal-gettemporalrelativetooption)
GetTemporalRelativeToOption(env: mut runtime.Env, t: &runtime.Temps, opts_slot: u64, rel_slot: u64): ?RelativeTo {
    raw := GetOptionProperty(env, t, opts_slot, "relativeTo")
    if word.IsSentinel(raw) {
        return none
    }
    if word.IsUndefined(raw) {
        return some(RelativeTo.None)
    }
    t.Store(mut *env.vs, rel_slot, raw)
    if word.IsObject(raw) {
        if IsTemporalPlainDate(env, t.Load(&*env.vs, rel_slot)) {
            pd := RequireTemporalPlainDate(env, t.Load(&*env.vs, rel_slot)) else { return none }
            return some(RelativeTo.Plain(date: pd.date))
        }
        if IsTemporalPlainDateTime(env, t.Load(&*env.vs, rel_slot)) {
            pdt := RequireTemporalPlainDateTime(env, t.Load(&*env.vs, rel_slot)) else { return none }
            return some(RelativeTo.Plain(date: pdt.dt.date))
        }
        if IsTemporalZonedDateTime(env, t.Load(&*env.vs, rel_slot)) {
            zdt := RequireTemporalZonedDateTime(env, t.Load(&*env.vs, rel_slot)) else { return none }
            return some(RelativeTo.Zoned(epoch: zdt.epoch_ns, zone: zdt.tz))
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
        var zone: ?TimeZoneInfo = none
        if !word.IsUndefined(tz_raw) {
            tz := ToTemporalTimeZoneIdentifier(env, tz_raw) else { return none }
            zone = some(tz)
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
        if tz_val := zone {
            off_beh := if has_off { OffsetBehavior.Option } else { OffsetBehavior.Wall }
            match_beh := if off_sub { OffsetMatchBehavior.Exact } else { OffsetMatchBehavior.Minutes }
            ep := InterpretISODateTimeOffset(res_dt, off_beh, off_ns, match_beh, &tz_val, TemporalDisambiguation.Compatible, TemporalOffsetOption.Reject) else {
                _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "relativeTo offset or epoch nanoseconds invalid")
                return none
            }
            return some(RelativeTo.Zoned(epoch: ep, zone: tz_val))
        }
        return some(RelativeTo.Plain(date: iso_d))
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
            return some(RelativeTo.Zoned(epoch: ep, zone: parsed.tz))
        }
        if parsed.has_z {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "UTC designator 'Z' not allowed in plain relativeTo string")
            return none
        }
        if !ISODateWithinLimits(parsed.dt.date) {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "relativeTo date out of representable range")
            return none
        }
        return some(RelativeTo.Plain(date: parsed.dt.date))
    }
    _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "relativeTo must be a Temporal object, plain object, string, or undefined")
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
