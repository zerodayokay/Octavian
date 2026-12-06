// Why: Verifies the `ServeTarget` persistent-child binary wire framing and malformed-length error handling.
// What: Two `test` blocks checking valid `magic` target requests/replies and `ServeEnd.BadWire` on oversized or truncated requests.
// How: Feeds synthetic little-endian framed byte streams through in-memory `Reader`/`Writer` buffers.

import std.text
import oct_checking.targets

test "octavian_fuzz --fuzz-target serves the hello, one reply per request, and stops at the end of input" (sys: &System) {
    Assert(FuzzTargetArg(["--seed=1", "--fuzz-target=magic"][..]).Must() == "magic")
    Assert(FuzzTargetArg(["--fuzz-target="][..]).IsNone())
    row := targets.TargetOf("magic").Must()
    // Two requests: "LUQ" (two compares passed) and an empty input (none).
    req := b"\x03\x00\x00\x00LUQ\x00\x00\x00\x00"
    var r := Reader.Of(req[..])
    var sink: [64]u8 = [0; 64]
    var out := text.Capped.New(mut sink[..])
    var w := out.Writer()
    var buf := sys.arena.Slice[u8](row.max_len).Must()
    Assert(ServeTarget(mut r, mut w, &row, buf) == ServeEnd.Done)
    b := out.Bytes()
    // Hello, cap; reply 1: two ids; reply 2: none.
    Assert(b.Len() == 8 + 12 + 4)
    Assert(b[0] == FuzzHello[0] && b[3] == FuzzHello[3] && GetU32(b[4..8]) == Trunc[u32](row.max_len))
    Assert(GetU32(b[8..12]) == 2 && GetU32(b[12..16]) == targets.MagicCovBase && GetU32(b[16..20]) == targets.MagicCovBase + 1)
    Assert(GetU32(b[20..24]) == 0)
}

test "a request longer than the target's cap or cut short is a bad wire" (sys: &System) {
    row := targets.TargetOf("spectrum").Must()
    var buf := sys.arena.Slice[u8](row.max_len).Must()
    var sink: [64]u8 = [0; 64]
    var out := text.Capped.New(mut sink[..])
    var w := out.Writer()
    too_long := b"\x01\x10\x00\x00"
    var r1 := Reader.Of(too_long[..])
    Assert(ServeTarget(mut r1, mut w, &row, buf) == ServeEnd.BadWire)
    cut := b"\x05\x00\x00\x00ab"
    var r2 := Reader.Of(cut[..])
    Assert(ServeTarget(mut r2, mut w, &row, buf) == ServeEnd.BadWire)
}
