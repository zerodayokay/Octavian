// Why: verifies overlap handling, element-width isolation, and data-cage boundary guards in `Copy*` and `Fill*`.
// What: tests for forward/backward overlapping `Copy32`, multi-width `Fill*`, `Fits` overflow guards, and end-of-cage bounds panics.
// How: initializes a committed window with sentinel bytes and checks every element inside and outside the operated range.

import oct_platform.vm
import std.testing

test "14.5: Copy moves whole elements up and down as memmove does and writes no byte outside its range" (sys: &System) {
    var tbl := vm.ReservationTable.New(sys.arena)
    defer tbl.Close()
    c := NewCage(mut tbl)
    defer c.Release(mut tbl)
    Fill8(&c, 0, 0xA5, Window)

    // Ten u32 elements 1..10 at Base.
    for i in 0..10 {
        Store32(&c, Base + Cast[u64](i) * 4, Cast[u32](i + 1))
    }
    // A disjoint copy, then an overlapping move up by two elements (it must run highest first) and one down by one.
    dst := Base + 256
    Copy32(&c, dst, Base, 10)
    for i in 0..10 {
        Assert(Load32(&c, dst + Cast[u64](i) * 4) == Cast[u32](i + 1))
    }
    Assert(Untouched(&c, dst, 40))
    Copy32(&c, dst + 8, dst, 8)
    expect_up := [1, 2, 1, 2, 3, 4, 5, 6, 7, 8]
    for i in 0..10 {
        Assert(Load32(&c, dst + Cast[u64](i) * 4) == Cast[u32](expect_up[i]))
    }
    Copy32(&c, dst, dst + 4, 9)
    expect_down := [2, 1, 2, 3, 4, 5, 6, 7, 8, 8]
    for i in 0..10 {
        Assert(Load32(&c, dst + Cast[u64](i) * 4) == Cast[u32](expect_down[i]))
    }
    Assert(Untouched(&c, dst, 40))

    // Each width copies its elements whole; n == 0 writes nothing.
    Store64(&c, Base + 512, 0x0807_0605_0403_0201)
    Copy8(&c, Base + 1024, Base + 512, 8)
    Copy16(&c, Base + 1040, Base + 512, 4)
    Copy64(&c, Base + 1056, Base + 512, 1)
    Assert(Load64(&c, Base + 1024) == 0x0807_0605_0403_0201)
    Assert(Load64(&c, Base + 1040) == 0x0807_0605_0403_0201)
    Assert(Load64(&c, Base + 1056) == 0x0807_0605_0403_0201)
    Copy64(&c, Base + 1088, Base + 512, 0)
    Assert(Load8(&c, Base + 1088) == 0xA5)
    Assert(Untouched(&c, Base + 1024, 8) && Untouched(&c, Base + 1040, 8) && Untouched(&c, Base + 1056, 8))

    // Overlapping up/down copies across 1-, 2-, and 8-byte widths.
    for i in 0..8 {
        Store8(&c, Base + 2048 + Cast[u64](i), Cast[u8](i + 1))
    }
    Copy8(&c, Base + 2050, Base + 2048, 6)
    Assert(Load8(&c, Base + 2050) == 1 && Load8(&c, Base + 2055) == 6)
    Copy8(&c, Base + 2048, Base + 2050, 6)
    Assert(Load8(&c, Base + 2048) == 1 && Load8(&c, Base + 2053) == 6)

    for i in 0..4 {
        Store16(&c, Base + 2112 + Cast[u64](i) * 2, Cast[u16](0x100 + i))
    }
    Copy16(&c, Base + 2114, Base + 2112, 3)
    Assert(Load16(&c, Base + 2114) == 0x100 && Load16(&c, Base + 2118) == 0x102)

    for i in 0..4 {
        Store64(&c, Base + 2176 + Cast[u64](i) * 8, Cast[u64](0x1000 + i))
    }
    Copy64(&c, Base + 2184, Base + 2176, 3)
    Assert(Load64(&c, Base + 2184) == 0x1000 && Load64(&c, Base + 2200) == 0x1002)
}

test "14.5: Fill stores every element of its range at each width and nothing outside it" (sys: &System) {
    var tbl := vm.ReservationTable.New(sys.arena)
    defer tbl.Close()
    c := NewCage(mut tbl)
    defer c.Release(mut tbl)
    Fill8(&c, 0, 0xA5, Window)

    Fill8(&c, Base + 1, 0x11, 3)
    Fill16(&c, Base + 16, 0x2222, 3)
    Fill32(&c, Base + 32, 0x3333_3333, 3)
    Fill64(&c, Base + 64, 0x4444_4444_4444_4444, 3)
    Fill32(&c, Base + 128, 0, 0)
    Assert(Load8(&c, Base + 1) == 0x11 && Load8(&c, Base + 3) == 0x11 && Untouched(&c, Base + 1, 3))
    Assert(Load16(&c, Base + 20) == 0x2222 && Untouched(&c, Base + 16, 6))
    Assert(Load32(&c, Base + 40) == 0x3333_3333 && Untouched(&c, Base + 32, 12))
    Assert(Load64(&c, Base + 80) == 0x4444_4444_4444_4444 && Untouched(&c, Base + 64, 24))
    Assert(Load8(&c, Base + 128) == 0xA5)
}

test "C9, 14.5: Fits bounds a bulk range by the usable data cage without overflow" {
    usable: u64 = 1 << 20
    Assert(Fits(0, usable / 8, 8, usable))
    Assert(!Fits(0, usable / 8 + 1, 8, usable))
    Assert(Fits(usable - 4, 1, 4, usable) && !Fits(usable - 4, 2, 4, usable))
    Assert(Fits(usable, 0, 1, usable) && !Fits(usable + 1, 0, 1, usable))
    // A count whose byte length overflows u64 is refused, not wrapped.
    Assert(!Fits(8, 0xFFFF_FFFF_FFFF_FFFF, 8, usable))
}

test "C9: a shared fill spanning the end of the usable data cage panics before accessing bytes" (sys: &System) {
    var tbl := vm.ReservationTable.New(sys.arena)
    defer tbl.Close()
    c := NewCage(mut tbl)
    defer c.Release(mut tbl)
    testing.ExpectPanic("assert")
    Fill64(&c, c.DataUsableSize() - 8, 0, 2)
}
