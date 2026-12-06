// Why: Verifies `FormatToISOString`, `FormatToString`, `FormatToDateString`, `FormatToTimeString`, and `FormatToUTCString` formatting and totality.
// What: Four `test` blocks covering ISO expanded years and range bounds, local/UTC string forms, and totality over extreme `i64` values.
// How: Invokes each stack-buffer formatter directly and asserts exact ASCII output lengths and strings.

// Formatted is the text a formatter wrote, or "" when it gave none.
Formatted(out: []u8, n: ?int): str {
    if len := n {
        return str.From(out[0..len]) else { "" }
    }
    return ""
}

// Iso is toISOString's text for tv in out, or "" when tv's year has no form.
Iso(tv: i64, out: mut [DateTextCap]u8): str from out {
    n := FormatToISOString(tv, out)
    return Formatted(out[0..DateTextCap], n)
}

test "toISOString: four-digit and expanded years, -1 ms, the range's ends" {
    var out: [DateTextCap]u8 = [0; DateTextCap]
    Assert(Iso(0, mut out) == "1970-01-01T00:00:00.000Z")
    Assert(Iso(-1, mut out) == "1969-12-31T23:59:59.999Z")
    Assert(Iso(45296789, mut out) == "1970-01-01T12:34:56.789Z")
    Assert(Iso(MaxTv, mut out) == "+275760-09-13T00:00:00.000Z")
    Assert(Iso(-MaxTv, mut out) == "-271821-04-20T00:00:00.000Z")
    Assert(Iso(TimeFromYear(0), mut out) == "0000-01-01T00:00:00.000Z")
    Assert(Iso(TimeFromYear(-1), mut out) == "-000001-01-01T00:00:00.000Z")
    Assert(Iso(TimeFromYear(10000), mut out) == "+010000-01-01T00:00:00.000Z")
    Assert(Iso(TimeFromYear(10000) - 1, mut out) == "9999-12-31T23:59:59.999Z")
    // A year with no six-digit form gives none.
    Assert(FormatToISOString(TimeFromYear(1000000), mut out).IsNone())
    Assert(FormatToISOString(TimeFromYear(999999), mut out).IsSome())
    Assert(FormatToISOString(TimeFromYear(-1000000), mut out).IsNone())
}

test "toString, toDateString, toTimeString: DateString, TimeString, TimeZoneString" {
    var out: [DateTextCap]u8 = [0; DateTextCap]
    n := FormatToString(0, mut out)
    Assert(Formatted(out[0..DateTextCap], some(n)) == "Thu Jan 01 1970 00:00:00 GMT+0000 (Coordinated Universal Time)")
    n1 := FormatToString(-1, mut out)
    Assert(Formatted(out[0..DateTextCap], some(n1)) == "Wed Dec 31 1969 23:59:59 GMT+0000 (Coordinated Universal Time)")
    n2 := FormatToString(-MaxTv, mut out)
    Assert(Formatted(out[0..DateTextCap], some(n2)) == "Tue Apr 20 -271821 00:00:00 GMT+0000 (Coordinated Universal Time)")
    n3 := FormatToDateString(MaxTv, mut out)
    Assert(Formatted(out[0..DateTextCap], some(n3)) == "Sat Sep 13 275760")
    n4 := FormatToDateString(TimeFromYear(0), mut out)
    Assert(Formatted(out[0..DateTextCap], some(n4)) == "Sat Jan 01 0000")
    n5 := FormatToDateString(TimeFromYear(-1), mut out)
    Assert(Formatted(out[0..DateTextCap], some(n5)) == "Fri Jan 01 -0001")
    n6 := FormatToTimeString(45296789, mut out)
    Assert(Formatted(out[0..DateTextCap], some(n6)) == "12:34:56 GMT+0000 (Coordinated Universal Time)")
    n7 := FormatToTimeString(-1, mut out)
    Assert(Formatted(out[0..DateTextCap], some(n7)) == "23:59:59 GMT+0000 (Coordinated Universal Time)")
    // The widest year of an i64 time value fills 68 bytes of DateTextCap.
    widest: i64 = -9223372036854775807
    Assert(FormatToString(widest, mut out) == 68)
}

test "every formatter is total on i64, the time values' type" {
    var out: [DateTextCap]u8 = [0; DateTextCap]
    ends: [4]i64 = [-9223372036854775807 - 1, -9223372036854775807, 9223372036854775806, 9223372036854775807]
    for tv in ends {
        Assert(FormatToString(tv, mut out) > 0)
        Assert(FormatToDateString(tv, mut out) > 0)
        Assert(FormatToTimeString(tv, mut out) > 0)
        Assert(FormatToUTCString(tv, mut out) > 0)
        // Their years have no six-digit form: step 6's RangeError.
        Assert(FormatToISOString(tv, mut out).IsNone())
    }
}

test "toUTCString: weekday, day, month, signed padded year, TimeString" {
    var out: [DateTextCap]u8 = [0; DateTextCap]
    n := FormatToUTCString(0, mut out)
    Assert(Formatted(out[0..DateTextCap], some(n)) == "Thu, 01 Jan 1970 00:00:00 GMT")
    n1 := FormatToUTCString(-MaxTv, mut out)
    Assert(Formatted(out[0..DateTextCap], some(n1)) == "Tue, 20 Apr -271821 00:00:00 GMT")
    n2 := FormatToUTCString(MaxTv - 1, mut out)
    Assert(Formatted(out[0..DateTextCap], some(n2)) == "Fri, 12 Sep 275760 23:59:59 GMT")
    n3 := FormatToUTCString(TimeFromYear(-10), mut out)
    Assert(Formatted(out[0..DateTextCap], some(n3)) == "Mon, 01 Jan -0010 00:00:00 GMT")
    n4 := FormatToUTCString(-1, mut out)
    Assert(Formatted(out[0..DateTextCap], some(n4)) == "Wed, 31 Dec 1969 23:59:59 GMT")
}
