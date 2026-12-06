// Why: verifies that `std.atomic.SharedBytes` keeps mixed-width concurrent updates tear-free and handles masked data-cage wrapping across all element widths.
// What: tests for mixed-width concurrent `Add16`/`Add32`/`Add64` isolation and high-bit `DataMask` wrapping.
// How: spawns worker tasks issuing interleaved 16-, 32-, and 64-bit atomic adds on adjacent bytes in a shared window.

import cage
import oct_platform.vm

MixedWidthWorker(c: &cage.Cage, base: u64, rounds: int) {
    for _ in 0..rounds {
        _ = Add16(c, base, 1)
        _ = Add16(c, base + 2, 1)
        _ = Add32(c, base + 4, 1)
        _ = Add64(c, base + 8, 1)
    }
}

test "A33, A34: SharedBytes mixed-width concurrent updates stay tear-free and isolated per element width" (sys: &System) {
    var tbl := vm.ReservationTable.New(sys.arena)
    defer tbl.Close()
    c := NewCage(mut tbl)
    defer c.Release(mut tbl)
    Fill8(&c, 0, 0xA5, Window)

    base := Base + 256
    Fill8(&c, base, 0, 16)
    scope s := sys.io.Scope() {
        for _ in 0..4 {
            s.go MixedWidthWorker(&c, base, 5_000)
        }
    }
    // 4 tasks * 5,000 = 20,000 increments on each sub-field; 32-bit view combines both 16-bit halves cleanly.
    Assert(Load16(&c, base) == 20_000)
    Assert(Load16(&c, base + 2) == 20_000)
    Assert(Load32(&c, base) == (u32(20_000) << 16) | u32(20_000))
    Assert(Load32(&c, base + 4) == 20_000)
    Assert(Load64(&c, base + 8) == 20_000)
    Assert(Untouched(&c, base, 16))
}

test "A34, C9: high bits above DataMask wrap cleanly into the usable data cage for all widths" (sys: &System) {
    var tbl := vm.ReservationTable.New(sys.arena)
    defer tbl.Close()
    c := NewCage(mut tbl)
    defer c.Release(mut tbl)
    Fill8(&c, 0, 0, Window)

    alias_bit := c.DataUsableSize()
    off := Base + 512
    Store64(&c, off | alias_bit, 0x1122_3344_5566_7788)
    Assert(Load64(&c, off) == 0x1122_3344_5566_7788)
    Assert(Load32(&c, off | alias_bit) == 0x5566_7788)
    Assert(Load16(&c, (off + 4) | alias_bit) == 0x3344)
    Assert(Load8(&c, (off + 7) | alias_bit) == 0x11)
    Assert(CompareExchange64(&c, off | alias_bit, 0x1122_3344_5566_7788, 0xCAFE_BABE_DEAD_BEEF) == 0x1122_3344_5566_7788)
    Assert(LoadSeqCst64(&c, off) == 0xCAFE_BABE_DEAD_BEEF)
}
