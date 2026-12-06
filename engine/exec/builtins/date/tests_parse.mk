// Why: Verifies `ParseDate` compliance on ISO Date Time String Formats, `toString`/`toUTCString` round trips, overflow rejection, and fuzz robustness.
// What: Seven `test` blocks including `test "dateparse"` fuzz target.
// How: Checks boundary strings, out-of-bounds rejections, 20,001 range-spanning round trips, and arbitrary fuzzer inputs for panic-free ISO round-trip invariants.

import jsmath = builtins.math
import std.testing

Parse(s: str): f64 {
    return ParseDate(s.AsBytes())
}

Rejects(s: str): bool {
    v := Parse(s)
    return v != v
}

test "Date Time String Format: date-only forms are UTC, absent elements are 01 and 00" {
    Assert(Parse("1970") == 0.0)
    Assert(Parse("1970-01") == 0.0)
    Assert(Parse("1970-01-01") == 0.0)
    Assert(Parse("1970-01-01T00:00") == 0.0)
    Assert(Parse("1970-01-01T00:00Z") == 0.0)
    Assert(Parse("1970-01-01T00:00:00") == 0.0)
    Assert(Parse("1970-01-01T00:00:00.000Z") == 0.0)
    Assert(Parse("1970T01:02") == 3720000.0)
    Assert(Parse("1970-02T00:00Z") == 2678400000.0)
    Assert(Parse("2000-02-29") == 951782400000.0)
    Assert(Parse("1969-12-31T23:59:59.999Z") == -1.0)
    Assert(Parse("1970-01-01T00:00:00+01:00") == -3600000.0)
    Assert(Parse("1970-01-01T00:00:00-23:59") == 86340000.0)
    Assert(Parse("1970-01-01T24:00") == 86400000.0)
    Assert(Parse("1970-01-01T24:00:00.000Z") == 86400000.0)
    // A fraction of other than three digits (see the OCTAVIAN mark in ParseIsoTime).
    Assert(Parse("1970-01-01T00:00:00.5Z") == 500.0)
    Assert(Parse("1970-01-01T00:00:00.12Z") == 120.0)
    Assert(Parse("1970-01-01T00:00:00.123456Z") == 123.0)
}

test "Date Time String Format: expanded years, -000000 rejected, the range's ends (test262 parse)" {
    Assert(Parse("+275760-09-13T00:00:00.000Z") == 8.64e15)
    Assert(Parse("-271821-04-20T00:00:00.000Z") == -8.64e15)
    Assert(Rejects("-271821-04-19T23:59:59.999Z"))
    Assert(Rejects("+275760-09-13T00:00:00.001Z"))
    Assert(Rejects("-000000-03-31T00:45Z"))
    Assert(Rejects("-000000-03-31T01:45"))
    Assert(Rejects("-000000-03-31T01:45:00+01:00"))
    Assert(Rejects("-000000"))
    Assert(Parse("+000000-01-01T00:00:00Z") == Cast[f64](TimeFromYear(0)))
    Assert(Parse("-000001-01-01T00:00:00Z") == Cast[f64](TimeFromYear(-1)))
    Assert(Parse("+001970-01-01") == 0.0)
    Assert(Parse("0000-01-01") == Cast[f64](TimeFromYear(0)))
    Assert(Rejects("+1970-01-01"))
    Assert(Rejects("+0019700-01-01"))
    Assert(Rejects("+999999-01-01"))
}

test "Date Time String Format: out-of-bounds and nonconforming elements give NaN" {
    Assert(Rejects(""))
    Assert(Rejects("1970-00-01"))
    Assert(Rejects("1970-13-01"))
    Assert(Rejects("1970-01-00"))
    Assert(Rejects("1970-01-32"))
    Assert(Rejects("1970-02-29"))
    Assert(Rejects("1900-02-29"))
    Assert(Rejects("1970-04-31"))
    Assert(Rejects("1970-01-01T25:00"))
    Assert(Rejects("1970-01-01T24:01"))
    Assert(Rejects("1970-01-01T24:00:01"))
    Assert(Rejects("1970-01-01T24:00:00.001"))
    Assert(Rejects("1970-01-01T00:60"))
    Assert(Rejects("1970-01-01T00:00:60"))
    Assert(Rejects("1970-01-01T00:00:00."))
    Assert(Rejects("1970-01-01T00:00:00.Z"))
    Assert(Rejects("1970-01-01T"))
    Assert(Rejects("1970-01-01T00"))
    Assert(Rejects("1970-01-01T0:00"))
    Assert(Rejects("1970-01-01 00:00"))
    Assert(Rejects("1970-01-01t00:00"))
    Assert(Rejects("1970-1-01"))
    Assert(Rejects("19700"))
    Assert(Rejects("197"))
    Assert(Rejects("1970-01-01T00:00:00+24:00"))
    Assert(Rejects("1970-01-01T00:00:00+01:60"))
    Assert(Rejects("1970-01-01T00:00:00+0100"))
    Assert(Rejects("1970-01-01T00:00:00Z "))
    Assert(Rejects("1970-01-01T00:00:00ZZ"))
    Assert(Rejects("1970-01-01T00:00:00+01"))
    Assert(Rejects("-"))
    Assert(Rejects("+"))
}

test "toString and toUTCString forms are read back (test262 parse/zero.js)" {
    Assert(Parse("Thu Jan 01 1970 00:00:00 GMT+0000 (Coordinated Universal Time)") == 0.0)
    Assert(Parse("Thu Jan 01 1970 00:00:00 GMT+0000") == 0.0)
    Assert(Parse("Thu Jan 01 1970 01:00:00 GMT+0100 (Central European Standard Time)") == 0.0)
    Assert(Parse("Wed Dec 31 1969 19:00:00 GMT-0500 ()") == 0.0)
    Assert(Parse("Thu, 01 Jan 1970 00:00:00 GMT") == 0.0)
    Assert(Parse("Tue, 20 Apr -271821 00:00:00 GMT") == -8.64e15)
    Assert(Parse("Tue Apr 20 -271821 00:00:00 GMT+0000") == -8.64e15)
    Assert(Parse("Sat, 13 Sep 275760 00:00:00 GMT") == 8.64e15)
    Assert(Parse("Sat Jan 01 0000 00:00:00 GMT+0000") == Cast[f64](TimeFromYear(0)))
    Assert(Rejects("Sat, 13 Sep 275760 00:00:01 GMT"))
    Assert(Rejects("Xyz Jan 01 1970 00:00:00 GMT+0000"))
    Assert(Rejects("Thu Foo 01 1970 00:00:00 GMT+0000"))
    Assert(Rejects("Thu Jan 01 1970 00:00:00 GMT+0000 (UTC"))
    Assert(Rejects("Thu Jan 01 1970 00:00:00 GMT+0000 x"))
    Assert(Rejects("Thu Jan 01 1970 00:00:00 GMT"))
    Assert(Rejects("Thu Jan 01 1970 00:00:00 UTC+0000"))
    Assert(Rejects("Thu Jan 01 1970 24:00:00 GMT+0000"))
    Assert(Rejects("Thu Jan 32 1970 00:00:00 GMT+0000"))
    Assert(Rejects("Thu Jan 01 197 00:00:00 GMT+0000"))
    Assert(Rejects("Thu Jan 01 1234567890 00:00:00 GMT+0000"))
    Assert(Rejects("Thu, 01 Jan 1970 00:00:00 GMT+0000"))
    Assert(Rejects("Thu, 01 Jan 1970 00:00:00"))
    Assert(Rejects("Thu,01 Jan 1970 00:00:00 GMT"))
    Assert(Rejects("Thu"))
}

test "Date.parse rejects years whose arithmetic would leave i64 (G1)" {
    // Twenty digits: without Run's cap, the run's value x 10 leaves i64.
    Assert(Rejects("Thu Jan 01 12345678901234567890 00:00:00 GMT+0000"))
    Assert(Rejects("Thu, 01 Jan -12345678901234567890 00:00:00 GMT"))
    // Nine digits past 292,300,000: without MaxParsedYear, day x msPerDay leaves i64.
    Assert(Rejects("Thu Jan 01 999999999 00:00:00 GMT+0000"))
    Assert(Rejects("Thu Jan 01 -999999999 00:00:00 GMT+0000"))
    Assert(Rejects("Thu, 01 Jan 999999999 00:00:00 GMT"))
    Assert(Rejects("Thu, 01 Jan -999999999 00:00:00 GMT"))
}

// RoundTrips formats tv in each form and parses it back: toISOString keeps milliseconds;
// toString and toUTCString hold whole seconds (21.4.3.2's equality is for those).
RoundTrips(tv: i64): bool {
    var out: [DateTextCap]u8 = [0; DateTextCap]
    want := Cast[f64](tv)
    iso := FormatToISOString(tv, mut out) else { return false }
    if ParseDate(out[0..iso]) != want {
        return false
    }
    whole := tv - MillisecondFromTime(tv)
    text := FormatToString(whole, mut out)
    if ParseDate(out[0..text]) != Cast[f64](whole) {
        return false
    }
    utc := FormatToUTCString(whole, mut out)
    return ParseDate(out[0..utc]) == Cast[f64](whole)
}

test "parse of each formatted form is the time value, across the whole range" {
    Assert(RoundTrips(0) && RoundTrips(-1) && RoundTrips(MaxTv) && RoundTrips(-MaxTv))
    Assert(RoundTrips(TimeFromYear(0)) && RoundTrips(TimeFromYear(-1)) && RoundTrips(TimeFromYear(10000)))
    // 20,001 values spread over the range, with varying times of day and milliseconds.
    step := MaxTv / 10000
    for i in -10000..10001 {
        tv := i64(i) * step + i64(i) * 7919 % 86400000
        if tv >= -MaxTv && tv <= MaxTv {
            Assert(RoundTrips(tv))
        }
    }
}

// FuzzDateParse checks, for any bytes, that Date.parse gives NaN or an integral time value
// within the range, and that the value survives toISOString and a second parse.
FuzzDateParse(data: []u8) {
    v := ParseDate(data)
    if v != v {
        return
    }
    // INVARIANT date-parse-fuzz: a parsed value is an integral time value within the range
    Assert(v >= -MaxTimeValue && v <= MaxTimeValue && v == jsmath.IntegerOrInfinity(v))
    tv := Cast[i64](v)
    var out: [DateTextCap]u8 = [0; DateTextCap]
    n := FormatToISOString(tv, mut out) else {
        // INVARIANT date-parse-fuzz: every year of the time value range has an ISO form
        Assert(false)
        return
    }
    // INVARIANT date-parse-fuzz: the ISO form parses back to the same time value
    Assert(ParseDate(out[0..n]) == v)
}

test "dateparse" {
    testing.Fuzz(FuzzDateParse)
}
