// Why: RelativeIndex must clamp NaN, infinities, and out-of-range signed offsets to [0, len] without panicking.
//
// What: Unit test for RelativeIndex across NaN, +Infinity, -Infinity, negative, and oversized indices.
//
// How: Calls RelativeIndex directly with IEEE-754 bit patterns and asserts exact clamped bounds.

test "O16 RelativeIndex handles NaN, infinities, and signed bounds without panicking (G1)" {
    nan := f64.FromBits(0x7FF8_0000_0000_0000)
    pos_inf := f64.FromBits(0x7FF0_0000_0000_0000)
    neg_inf := f64.FromBits(0xFFF0_0000_0000_0000)
    Assert(RelativeIndex(nan, 10) == 0)
    Assert(RelativeIndex(nan, 0) == 0)
    Assert(RelativeIndex(neg_inf, 10) == 0)
    Assert(RelativeIndex(pos_inf, 10) == 10)
    Assert(RelativeIndex(-3.0, 10) == 7)
    Assert(RelativeIndex(-20.0, 10) == 0)
    Assert(RelativeIndex(4.0, 10) == 4)
    Assert(RelativeIndex(99.0, 10) == 10)
}
