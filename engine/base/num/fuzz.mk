// Why: Fuzzes all `oct_base.num` parsing and formatting entry points against the independent `std.big` reference models.
// What: `FuzzNumconv` fuzz target body and per-mode oracle assertion helpers.
// How: Dispatches payload bytes across `StringToNumber`, `ParseFloatPrefix`, `ParseInt`, `NumberToString`, `NumberToRadixString`, `ToFixed`, `ToExponential`, and `ToPrecision` inside a bounded 64 KiB `FixedHeap` sub-arena.

import std.math
import std.mem

// Inputs are cut to this many payload bytes: well past the 768 significant digits that can decide
// a double, while keeping each input's model arithmetic bounded (a hang is a fuzz failure).
const NumconvMaxPayload = 2048

// The fixed heap under one input's arena. The payload cap and the model's bound on output
// exponents (ModelOutExpMax) bound every model value, and every model check frees its sub-arena
// when it returns. The corpus's `*_max_digits*` seeds are the largest inputs; their replay fails
// FuzzNumconv if they ever outgrow this heap.
const NumconvHeapBytes = 65536

/// Fuzz target body of `numconv`. The first byte picks
/// a mode, the rest is the payload:
/// 0 StringToNumber, 1 parseFloat, 2 parseInt (payload byte 0 picks the radix, -1..38),
/// 3 the double whose little-endian bits are payload bytes 0..8 (byte 8 picks fraction digits and
/// precision, -1..102; byte 9 the radix, 0..37), 4 the double StringToNumber reads from
/// payload[2..] (bytes 0 and 1 pick as in mode 3).
/// Every result must agree with the big-decimal reference model; no input reaches a panic.
export FuzzNumconv(data: []u8) {
    if data.Len() == 0 {
        return
    }
    NumconvRunFixed(data) else {
        // INVARIANT numconv-fuzz: the payload cap bounds every model value far below NumconvHeapBytes, so an input that runs out is a finding, never a skipped input
        Panic("numconv: an input ran the model out of its fixed heap")
    }
}

// Runs the non-empty input data over an arena on a fixed heap of NumconvHeapBytes.
NumconvRunFixed(data: []u8): OutOfMemory!void {
    var scratch: [NumconvHeapBytes]u8 = [0; NumconvHeapBytes]
    fh := mem.FixedHeap.New(mut scratch[0..NumconvHeapBytes])
    var a := try Arena.NewIn(fh.Alloc())
    defer a.Free()
    end := NumconvMin(data.Len(), NumconvMaxPayload + 1)
    try NumconvRun(&a, data[0] % 5, data[1..end])
}

// Decodes the payload of mode and runs its checks. A payload that is not UTF-8 is no JavaScript
// string the engine hands these functions, so the string modes skip it.
NumconvRun(a: &Arena, mode: u8, payload: []u8): OutOfMemory!void {
    if mode == 0 {
        _ = try NumconvStringToNumber(a, payload)
    } else if mode == 1 {
        try NumconvParseFloat(a, payload)
    } else if mode == 2 {
        try NumconvParseInt(a, payload)
    } else if mode == 3 {
        try NumconvDouble(a, NumconvBits(payload), NumconvByte(payload, 8), NumconvByte(payload, 9))
    } else {
        x := try NumconvStringToNumber(a, payload[NumconvMin(2, payload.Len())..payload.Len()])
        try NumconvDouble(a, x, NumconvByte(payload, 0), NumconvByte(payload, 1))
    }
}

NumconvMin(x: int, y: int): int {
    return if x < y { x } else { y }
}

// Byte i of p, 0 past its end.
NumconvByte(p: []u8, i: int): u8 {
    return if i < p.Len() { p[i] } else { 0 }
}

// The double whose little-endian bits are p[0..8], missing bytes 0.
NumconvBits(p: []u8): f64 {
    var bits: u64 = 0
    for i in 0..8 {
        bits = bits | (u64(NumconvByte(p, i)) << (8 * i))
    }
    return f64.FromBits(bits)
}

// Checks StringToNumber of the bytes p against the model and returns its result (NaN when p is
// not UTF-8).
NumconvStringToNumber(a: &Arena, p: []u8): OutOfMemory!f64 {
    s := str.From(p) else { return math.Nan }
    got := StringToNumber(s)
    // INVARIANT numconv-fuzz: StringToNumber is the correctly rounded value of every StringNumericLiteral
    Assert(try ModelCheckStringToNumber(a, s, got))
    return got
}

NumconvParseFloat(a: &Arena, p: []u8): OutOfMemory!void {
    s := str.From(p) else { return }
    // INVARIANT numconv-fuzz: parseFloat is the correctly rounded value of the longest StrDecimalLiteral prefix
    Assert(try ModelCheckParseFloat(a, s, ParseFloatPrefix(s)))
}

// p[0] picks the radix, -1..38: 0 (10, or 16 after "0x"), 2..36 and both sides of them.
NumconvParseInt(a: &Arena, p: []u8): OutOfMemory!void {
    radix := i32(NumconvByte(p, 0) % 40) - 1
    s := str.From(p[NumconvMin(1, p.Len())..p.Len()]) else { return }
    // INVARIANT numconv-fuzz: parseInt is the correctly rounded exact integer in every radix
    Assert(try ModelCheckParseInt(a, s, radix, ParseInt(s, radix)))
}

// Checks every number-to-string conversion of x against the model: toString in radix 10 and in
// the radix rbyte picks, toFixed, toExponential and toPrecision with the digits arg picks.
NumconvDouble(a: &Arena, x: f64, arg: u8, rbyte: u8): OutOfMemory!void {
    ts := try NumberToString(a, x)
    // INVARIANT numconv-fuzz: Number::toString(x, 10) is the shortest, nearest decimal in the specification's layout
    Assert(try ModelCheckToString(a, x, ts))
    if math.IsFinite(x) {
        want := if x == 0.0 { 0.0 } else { x }
        // INVARIANT numconv-fuzz: Number(String(x)) === x, -0 reading back as +0
        Assert(StringToNumber(ts).Bits() == want.Bits())
    }
    digits := i32(arg % 104) - 1
    try NumconvRadix(a, x, i32(rbyte % 38), ts)
    try NumconvFixed(a, x, digits, ts)
    try NumconvExponential(a, x, digits, ts)
    try NumconvPrecision(a, x, digits, ts)
}

// Whether a conversion's failure e was the RangeError its arguments call for.
NumconvRangeErrorOk(e: NumError, want_range: bool): OutOfMemory!bool {
    match e {
        OutOfMemory { fail OutOfMemory }
        NumRangeError { return want_range }
    }
}

NumconvRadix(a: &Arena, x: f64, radix: i32, ts: str): OutOfMemory!void {
    bad := radix < 2 || radix > 36
    out := NumberToRadixString(a, x, radix) else e {
        // INVARIANT numconv-fuzz: toString throws RangeError exactly for a radix outside 2..36 (21.1.3.6 step 3, SnapToInteger)
        Assert(try NumconvRangeErrorOk(e, bad))
        return
    }
    // INVARIANT numconv-fuzz: toString returns a string for every radix in 2..36
    Assert(!bad)
    if radix == 10 || ModelSpecialString(x).IsSome() {
        // INVARIANT numconv-fuzz: radix 10, NaN, zeros and infinities print as Number::toString(x) in every radix
        Assert(out == ts)
        return
    }
    // INVARIANT numconv-fuzz: radix toString has the exact integer part and the shortest fraction that reads back as x
    Assert(try ModelCheckRadix(a, x, Cast[int](radix), out))
}

NumconvFixed(a: &Arena, x: f64, f: i32, ts: str): OutOfMemory!void {
    // 21.1.3.3 steps 5-6: the range check comes before the finiteness check.
    bad := f < 0 || f > 100
    out := ToFixed(a, x, f) else e {
        // INVARIANT numconv-fuzz: toFixed throws RangeError exactly when fractionDigits is outside 0..100
        Assert(try NumconvRangeErrorOk(e, bad))
        return
    }
    // INVARIANT numconv-fuzz: toFixed returns a string for fractionDigits in 0..100
    Assert(!bad)
    if !math.IsFinite(x) {
        // INVARIANT numconv-fuzz: toFixed of NaN or an infinity is Number::toString(x)
        Assert(out == ts)
        return
    }
    // INVARIANT numconv-fuzz: toFixed has f digits after the point, nearest x with ties up
    Assert(try ModelCheckToFixed(a, x, Cast[int](f), out, ts))
}

NumconvExponential(a: &Arena, x: f64, f: i32, ts: str): OutOfMemory!void {
    shortest := ToExponential(a, x, 0, false) else e {
        // INVARIANT numconv-fuzz: toExponential with an undefined fractionDigits never throws RangeError
        Assert(try NumconvRangeErrorOk(e, false))
        return
    }
    // 21.1.3.2 steps 4-6: a non-finite x returns Number::toString(x) before the range check.
    if !math.IsFinite(x) {
        // INVARIANT numconv-fuzz: toExponential() of NaN or an infinity is Number::toString(x)
        Assert(shortest == ts)
    } else {
        // INVARIANT numconv-fuzz: toExponential() has the fewest digits that read back as x, the nearest of them
        Assert(try ModelCheckToExponential(a, x, 0, false, shortest))
    }
    bad := math.IsFinite(x) && (f < 0 || f > 100)
    out := ToExponential(a, x, f, true) else e {
        // INVARIANT numconv-fuzz: toExponential throws RangeError exactly for a finite x and fractionDigits outside 0..100
        Assert(try NumconvRangeErrorOk(e, bad))
        return
    }
    // INVARIANT numconv-fuzz: toExponential returns a string unless it must throw
    Assert(!bad)
    if !math.IsFinite(x) {
        // INVARIANT numconv-fuzz: toExponential of NaN or an infinity is Number::toString(x)
        Assert(out == ts)
        return
    }
    // INVARIANT numconv-fuzz: toExponential(f) has f + 1 digits nearest x with ties up
    Assert(try ModelCheckToExponential(a, x, Cast[int](f), true, out))
}

NumconvPrecision(a: &Arena, x: f64, p: i32, ts: str): OutOfMemory!void {
    undef := ToPrecision(a, x, 0, false) else e {
        // INVARIANT numconv-fuzz: toPrecision with an undefined precision never throws RangeError
        Assert(try NumconvRangeErrorOk(e, false))
        return
    }
    // INVARIANT numconv-fuzz: toPrecision with an undefined precision is ToString(x) (21.1.3.5 step 2)
    Assert(undef == ts)
    // 21.1.3.5 steps 4-6: a non-finite x returns Number::toString(x) before the range check.
    bad := math.IsFinite(x) && (p < 1 || p > 100)
    out := ToPrecision(a, x, p, true) else e {
        // INVARIANT numconv-fuzz: toPrecision throws RangeError exactly for a finite x and precision outside 1..100
        Assert(try NumconvRangeErrorOk(e, bad))
        return
    }
    // INVARIANT numconv-fuzz: toPrecision returns a string unless it must throw
    Assert(!bad)
    if !math.IsFinite(x) {
        // INVARIANT numconv-fuzz: toPrecision of NaN or an infinity is Number::toString(x)
        Assert(out == ts)
        return
    }
    // INVARIANT numconv-fuzz: toPrecision(p) has p digits nearest x with ties up, in the specification's layout
    Assert(try ModelCheckToPrecision(a, x, Cast[int](p), out))
}
