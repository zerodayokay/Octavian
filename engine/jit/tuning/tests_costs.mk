// Why: target operation cost tables must retain their calibrated x86-64 values.
//
// What: unit test checking every field of OpCostsX64.
//
// How: asserts the expected integer, floating-point, constant, and vector costs on OpCostsX64.

test "L7-05 costs: x86-64's table holds 12 6.5's integers" (sys: &System) {
    _ = sys
    c := OpCostsX64
    Assert(c.const_imm == 0 && c.const_wide == 1)
    Assert(c.int_simple == 1 && c.int_mul == 3 && c.int_div == 20)
    Assert(c.float_simple == 4 && c.float_div == 15 && c.float_sqrt == 20)
    Assert(c.float_libm == 20 && c.vec == 4)
}
