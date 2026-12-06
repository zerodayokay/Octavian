// Why: RFC 9557 / ECMA-Temporal string parsers must accept valid forms and reject malformed or out-of-range inputs.
//
// What: Unit tests for ParseTemporalInstantString, ParseTemporalTimeZoneString, and ParseTemporalDurationString.
//
// How: Verifies boundary epoch instants, sub-minute offsets, leap-second clamping, and critical annotations.

import oct_base.num

test "temporal: ParseTemporalInstantString valid forms and exact extremes" {
    Assert(ParseTemporalInstantString(b"1970-01-01T00:00:00Z").Must().Eq(&num.I128Zero))
    Assert(ParseTemporalInstantString(b"1970-01-01t00:00:00z").Must().Eq(&num.I128Zero))
    Assert(ParseTemporalInstantString(b"1970-01-01 00:00Z").Must().Eq(&num.I128Zero))
    Assert(ParseTemporalInstantString(b"19700101T000000+0000").Must().Eq(&num.I128Zero))
    Assert(ParseTemporalInstantString(b"1970-01-01T00:00:00-00:00").Must().Eq(&num.I128Zero))

    // Sub-minute offset in DateTimeUTCOffset (allowed for Instant strings)
    Assert(ParseTemporalInstantString(b"1970-01-01T00:19:32.37+00:19:32.37").Must().Eq(&num.I128Zero))
    // Comma decimal separator & leap second 60 clamped to 59
    Assert(ParseTemporalInstantString(b"1970-01-01T00:00:60,5Z").Must().Eq(&num.I128.FromI64(59_500_000_000)))

    // Offset applied BEFORE IsValidEpochNanoseconds boundary check
    min_shifted := ParseTemporalInstantString(b"-271821-04-19T23:00-01:00").Must()
    Assert(min_shifted.Eq(&MinEpochNs))
    max_shifted := ParseTemporalInstantString(b"+275760-09-13T23:59:59.999999999+23:59:59.999999999").Must()
    Assert(max_shifted.Eq(&MaxEpochNs))

    // Valid annotations: critical TimeZoneAnnotation, calendar u-ca, unknown non-critical
    Assert(ParseTemporalInstantString(b"1970-01-01T00:00Z[!America/New_York][u-ca=iso8601][foo=bar]").Must().Eq(&num.I128Zero))
    Assert(ParseTemporalInstantString(b"1970-01-01T00:00Z[+05:30][u-ca=iso8601][u-ca=gregory]").Must().Eq(&num.I128Zero))
}

test "temporal: ParseTemporalInstantString rejects malformed and out-of-range inputs" {
    invalid: [19]str = [
        "",
        "1970-01-01",
        "1970-01-01T00:00",
        "1970-01-01T00:00Z trailing",
        "-000000-01-01T00:00Z",
        "\u{2212}000001-01-01T00:00Z",
        "2020-0101T00:00Z",
        "202001-01T00:00Z",
        "2020-01-01T00:0000Z",
        "2020-01-01T0000:00Z",
        "2020-01-01T00:00:00.1234567890Z",
        "2020-01-01T00:00:00.Z",
        "2020-01-01T00:00:00+01:00:60",
        "2020-02-30T00:00:00Z",
        "1970-01-01T00:00Z[!foo=bar]",
        "1970-01-01T00:00Z[!u-ca=iso8601][u-ca=gregory]",
        "1970-01-01T00:00Z[+01:00:00]",
        "-271821-04-19T23:59:59.999999999Z",
        "+275760-09-13T00:00:00.000000001Z",
    ]
    for s in invalid {
        Assert(ParseTemporalInstantString(s.AsBytes()).IsNone())
    }
}

test "temporal: ParseTemporalTimeZoneString and ParseTemporalDurationString" {
    tz_ny := ParseTemporalTimeZoneString(b"america/new_york").Must()
    Assert(!tz_ny.is_offset && TimeZoneName(&tz_ny) == "America/New_York")
    tz_neg0 := ParseTemporalTimeZoneString(b"-00:00").Must()
    Assert(tz_neg0.is_offset && tz_neg0.offset_ns == 0)
    tz_off := ParseTemporalTimeZoneString(b"+0530").Must()
    Assert(tz_off.is_offset && tz_off.offset_ns == 5 * NsPerHour + 30 * NsPerMinute)
    tz_dt := ParseTemporalTimeZoneString(b"2020-01-01T00:00+01:00[asia/tokyo]").Must()
    Assert(!tz_dt.is_offset && TimeZoneName(&tz_dt) == "Asia/Tokyo")
    tz_z := ParseTemporalTimeZoneString(b"2020-01-01T00:00Z").Must()
    Assert(!tz_z.is_offset && TimeZoneName(&tz_z) == "UTC")

    bad_tz: [6]str = ["Z", "Mars/Phobos", "+01:00:00", "2020-01-01", "2020-01-01T00:00+01:00:00", "2020-01-01[+01:00:00]"]
    for s in bad_tz {
        Assert(ParseTemporalTimeZoneString(s.AsBytes()).IsNone())
    }

    d1 := ParseTemporalDurationString(b"PT1H30M45.123456789S").Must()
    Assert(d1.years.IsZero() && d1.days.IsZero())
    expected_ns := NsPerHour + 30 * NsPerMinute + 45 * NsPerSecond + 123_456_789
    Assert(d1.time_ns.Eq(&num.I128.FromI64(expected_ns)))

    d2 := ParseTemporalDurationString(b"-PT0.5H").Must()
    Assert(d2.time_ns.Eq(&num.I128.FromI64(-1_800 * NsPerSecond)))

    bad_dur: [5]str = ["P", "PT", "PT1.5H30M", "PT1S.", "\u{2212}PT1S"]
    for s in bad_dur {
        Assert(ParseTemporalDurationString(s.AsBytes()).IsNone())
    }
}
