// Why: Every IANA time zone in std.time.tzdata must resolve case-insensitively and parse valid TZif transitions and POSIX footers.
//
// What: Unit tests for all 598 tzdata zones, DST transitions, fractional offsets, and far-future (> 2262) POSIX TZ rules.
//
// How: Queries GetAvailableNamedTimeZoneIdentifier and GetNamedTimeZoneOffsetNanoseconds across tzdata entries.

import oct_base.num
import std.time.tzdata

test "temporal: all 598 tzdata zones resolve case-insensitively and load valid TZif" {
    t := TzNameText.AsBytes()
    for idx in 0..TzNameCount {
        start := if idx == 0 { 0 } else { int(TzNameEnd[idx - 1]) }
        end := int(TzNameEnd[idx])
        name := TzNameText[start..end]
        // Binary search order + canonical return
        canon := GetAvailableNamedTimeZoneIdentifier(t[start..end]).Must()
        Assert(canon == name)
        // Lowercase roundtrip
        var lower: [64]u8 = [0; 64]
        Assert(name.AsBytes().Len() <= 64)
        for j in 0..name.AsBytes().Len() {
            c := t[start + j]
            lower[j] = if c >= b'A' && c <= b'Z' { c + 32 } else { c }
        }
        canon2 := GetAvailableNamedTimeZoneIdentifier(lower[0..name.AsBytes().Len()]).Must()
        Assert(canon2 == name)
        // Database bytes exist and parse cleanly
        raw := tzdata.Database.find(name).Must()
        Assert(!GetNamedTimeZoneOffsetNanoseconds(name, num.I128Zero).IsNone())
        _ = raw
    }
}

test "temporal: TZif DST transitions, fractional offsets, and far-future POSIX TZ footer (> 2262)" {
    // UTC
    Assert(GetNamedTimeZoneOffsetNanoseconds("UTC", num.I128Zero).Must() == 0)

    // Asia/Kathmandu (historically +05:30 in 1970, +05:45 since 1986) and Pacific/Kiritimati (+14:00)
    Assert(GetNamedTimeZoneOffsetNanoseconds("Asia/Kathmandu", num.I128Zero).Must() == 19_800 * NsPerSecond)
    Assert(GetNamedTimeZoneOffsetNanoseconds("Asia/Kathmandu", ParseTemporalInstantString(b"2020-01-01T00:00:00Z").Must()).Must() == 20_700 * NsPerSecond)
    Assert(GetNamedTimeZoneOffsetNanoseconds("Pacific/Kiritimati", num.I128.FromI64(1_700_000_000 * NsPerSecond)).Must() == 14 * NsPerHour)

    // America/New_York spring forward 2024-03-10T07:00:00Z: -5h before, -4h after
    ny_spring_before := ParseTemporalInstantString(b"2024-03-10T06:59:59Z").Must()
    ny_spring_after := ParseTemporalInstantString(b"2024-03-10T07:00:00Z").Must()
    Assert(GetNamedTimeZoneOffsetNanoseconds("America/New_York", ny_spring_before).Must() == -5 * NsPerHour)
    Assert(GetNamedTimeZoneOffsetNanoseconds("America/New_York", ny_spring_after).Must() == -4 * NsPerHour)

    // Spring-forward gap (02:30 local doesn't exist -> count == 0)
    gap_dt := ISODateTime(date: ISODate(year: 2024, month: 3, day: 10), time: TimeRecord(hour: 2, minute: 30, second: 0, millisecond: 0, microsecond: 0, nanosecond: 0))
    Assert(GetNamedTimeZoneEpochNanoseconds("America/New_York", gap_dt).Must().count == 0)

    // Fall-back repeat 2024-11-03T01:30:00 local has 2 possible UTC instants
    rep_dt := ISODateTime(date: ISODate(year: 2024, month: 11, day: 3), time: TimeRecord(hour: 1, minute: 30, second: 0, millisecond: 0, microsecond: 0, nanosecond: 0))
    rep := GetNamedTimeZoneEpochNanoseconds("America/New_York", rep_dt).Must()
    Assert(rep.count == 2)
    Assert(rep.ep1.Sub(rep.ep0).Must().Eq(&num.I128.FromI64(NsPerHour)))

    // Year 2500 (past 2262 std.time.Time limit): Europe/Berlin winter (+1h) vs summer (+2h) via POSIX TZ footer
    jan2500 := ParseTemporalInstantString(b"2500-01-15T12:00:00Z").Must()
    jul2500 := ParseTemporalInstantString(b"2500-07-15T12:00:00Z").Must()
    Assert(GetNamedTimeZoneOffsetNanoseconds("Europe/Berlin", jan2500).Must() == NsPerHour)
    Assert(GetNamedTimeZoneOffsetNanoseconds("Europe/Berlin", jul2500).Must() == 2 * NsPerHour)

    // Offset formatting
    var buf: [6]u8 = FormatOffsetTimeZoneIdentifier(0)
    Assert(BytesEq(buf[..], b"+00:00"))
    buf = FormatOffsetTimeZoneIdentifier(-19_800 * NsPerSecond)
    Assert(BytesEq(buf[..], b"-05:30"))
}
