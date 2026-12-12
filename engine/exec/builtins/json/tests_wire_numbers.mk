// Why: Common request fields and small response bodies cross fast-path boundaries.
// What: Verify number scanning and the inline-to-arena JSON output transition.
// How: Compare binary64 bits against the general conversion and every spilled byte against its source.

import oct_base.num
import oct_object.value

test "JSON number scan preserves signed zero, exact decimals, exponents and long significands" {
    for token in [
        "0", "-0.0", "-0.00000000000000", "0.00000000000001", "0.1", "12.75", "-13.95",
        "2147483647", "-2147483648", "2147483648", "-2147483649", "1796963805631",
        "999999999999999", "-99999999999999.9", "999999999999999.9", "9007199254740993",
        "18446744073709551616", "18446744073709551616.125", "0.12345678901234567890123456789",
        "1.00000000000000011102230246251565404236316680908203125", "1.25e2", "-1.25E-2",
        "5e-324", "-1e-400", "1.0e400",
    ] {
        scan := ScanNumberFast(token.AsBytes(), 0)
        Assert(scan.ok && scan.next_pos == token.AsBytes().Len())
        Assert(value.NumberValue(scan.v).Bits() == num.StringToNumber(token).Bits())
    }
    for bad in ["-01.5", "1.", "-.5", "0.e1", "-0.1e", "13.95E+", "1e-"] {
        Assert(!ScanNumberFast(bad.AsBytes(), 0).ok)
    }
}

test "JSON inline output grows without truncating a full buffer" (sys: &System) {
    var sc := try Arena.New(sys.heap)
    defer sc.Free()
    var inline_buf: [InlineOutputBytes]u8 = [0; InlineOutputBytes]
    var out := NewOutputBuf(&sc, mut inline_buf, InlineOutputBytes)
    for i in 0..InlineOutputBytes {
        try out.PushByte(Trunc[u8](i))
    }
    Assert(out.Len() == InlineOutputBytes && out.buf.Len() == InlineOutputBytes)
    try out.AppendAscii("end")
    Assert(out.Len() == InlineOutputBytes + 3)
    for i in 0..InlineOutputBytes {
        Assert(out.Slice()[i] == Trunc[u8](i))
    }
    Assert(BytesEqFast(out.Slice()[InlineOutputBytes..], "end".AsBytes()))
}
