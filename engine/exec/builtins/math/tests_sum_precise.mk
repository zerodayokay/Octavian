// Why: Verify `SumPrecise` state transitions, rounding ties, carry propagation, size invariants, and bit-exact agreement with an exact rational oracle.
// What: `SumOf`, `OracleCase`, `OracleValues`, `OracleCases`, and seven `test` blocks.
// How: Exercises `-0`/`NaN`/`Infinity` rules, subnormal and overflow cancellation, worst-case `AddsPerCarry` accumulation, and 45 `fractions.Fraction`-verified test vectors.

// SumOf runs the accumulator over xs as Math.sumPrecise's loop would.
SumOf(xs: []f64): f64 {
    var acc := SumPrecise.New()
    for x in xs {
        acc.Add(x)
    }
    return acc.Result()
}

test "sumPrecise states: -0, NaN, infinities (test262 sum-is-*)" {
    empty: [0]f64 = []
    Assert(Same(SumOf(empty[0..0]), -0.0))
    Assert(Same(SumOf([-0.0][0..1]), -0.0))
    Assert(Same(SumOf([-0.0, -0.0][0..2]), -0.0))
    Assert(Same(SumOf([-0.0, 0.0][0..2]), 0.0))
    Assert(Same(SumOf([0.0][0..1]), 0.0))
    Assert(Same(SumOf([1.0, -1.0][0..2]), 0.0))
    Assert(Same(SumOf([-1.0, 1.0, -0.0][0..3]), 0.0))
    Assert(Same(SumOf([Inf][0..1]), Inf))
    Assert(Same(SumOf([Inf, Inf][0..2]), Inf))
    Assert(Same(SumOf([-Inf][0..1]), -Inf))
    Assert(Same(SumOf([-Inf, -Inf][0..2]), -Inf))
    Assert(Same(SumOf([Inf, -Inf][0..2]), Nan))
    Assert(Same(SumOf([-Inf, Inf][0..2]), Nan))
    Assert(Same(SumOf([Nan][0..1]), Nan))
    Assert(Same(SumOf([0.0, Nan][0..2]), Nan))
    Assert(Same(SumOf([Nan, Inf][0..2]), Nan))
    Assert(Same(SumOf([Inf, Nan][0..2]), Nan))
    // Finite values beside an infinity do not matter, an overflow of finite values neither.
    Assert(Same(SumOf([1e308, 1e308, -Inf][0..3]), -Inf))
}

test "sumPrecise exact sums (test262 sum.js)" {
    Assert(Same(SumOf([1.0, 2.0, 3.0][0..3]), 6.0))
    Assert(Same(SumOf([1e308][0..1]), 1e308))
    Assert(Same(SumOf([1e308, -1e308][0..2]), 0.0))
    Assert(Same(SumOf([0.1][0..1]), 0.1))
    Assert(Same(SumOf([0.1, 0.1][0..2]), 0.2))
    Assert(Same(SumOf([0.1, -0.1][0..2]), 0.0))
    Assert(Same(SumOf([1e308, 1e308, 0.1, 0.1, 1e30, 0.1, -1e30, -1e308, -1e308][0..9]), 0.30000000000000004))
    Assert(Same(SumOf([1e30, 0.1, -1e30][0..3]), 0.1))
    Assert(Same(SumOf([8.98846567431158e+307, 8.988465674311579e+307, -1.7976931348623157e+308][0..3]), 9.9792015476736e+291))
    Assert(Same(SumOf([-5.630637621603525e+255, 9.565271205476345e+307, 2.9937604643020797e+292][0..3]), 9.565271205476347e+307))
    Assert(Same(SumOf([6.739986666787661e+66, 2.0, -1.2689709186578243e-116, 1.7046015739467354e+308, -9.979201547673601e+291, 6.160926733208294e+307, -3.179557053031852e+234, -7.027282978772846e+307, -0.7500000000000001][0..9]), 1.61796594939028e+308))
    Assert(Same(SumOf([0.31150493246968836, -8.988465674311582e+307, 1.8315037361673755e-270, -15.999999999999996, 2.9999999999999996, 7.345200721499384e+164, -2.033582473639399, -8.98846567431158e+307, -3.5737295155405993e+292, 4.13894772383715e-124, -3.6111186457260667e-35, 2.387234887098013e+180, 7.645295562778372e-298, 3.395189016861822e-103, -2.6331611115768973e-149][0..15]), -Inf))
    Assert(Same(SumOf([-1.1442589134409902e+308, 9.593842098384855e+138, 4.494232837155791e+307, -1.3482698511467367e+308, 4.494232837155792e+307][0..5]), -1.5936821971565685e+308))
    Assert(Same(SumOf([-1.1442589134409902e+308, 4.494232837155791e+307, -1.3482698511467367e+308, 4.494232837155792e+307][0..4]), -1.5936821971565687e+308))
    Assert(Same(SumOf([9.593842098384855e+138, -6.948356297254111e+307, -1.3482698511467367e+308, 4.494232837155792e+307][0..4]), -1.5936821971565685e+308))
    Assert(Same(SumOf([-2.534858246857893e+115, 8.988465674311579e+307, 8.98846567431158e+307][0..3]), 1.7976931348623157e+308))
    Assert(Same(SumOf([1.3588124894186193e+308, 1.4803986201152006e+223, 6.741349255733684e+307][0..3]), Inf))
    Assert(Same(SumOf([6.741349255733684e+307, 1.7976931348623155e+308, -7.388327292663961e+41][0..3]), Inf))
    Assert(Same(SumOf([-1.9807040628566093e+28, 1.7976931348623157e+308, 9.9792015476736e+291][0..3]), 1.7976931348623157e+308))
    Assert(Same(SumOf([-1.0214557991173964e+61, 1.7976931348623157e+308, 8.98846567431158e+307, -8.988465674311579e+307][0..4]), 1.7976931348623157e+308))
    Assert(Same(SumOf([1.7976931348623157e+308, 7.999999999999999, -1.908963895403937e-230, 1.6445950082320264e+292, 2.0734856707605806e+205][0..5]), Inf))
    Assert(Same(SumOf([6.197409167220438e-223, -9.979201547673601e+291, -1.7976931348623157e+308][0..3]), -Inf))
    Assert(Same(SumOf([4.49423283715579e+307, 8.944251746776101e+307, -0.0002441406250000001, 1.1752060710043817e+308, 4.940846717201632e+292, -1.6836699406454528e+308][0..6]), 8.353845887521184e+307))
    Assert(Same(SumOf([8.988465674311579e+307, 7.999999999999998, 7.029158107234023e-308, -2.2303483759420562e-172, -1.7976931348623157e+308, -8.98846567431158e+307][0..6]), -1.7976931348623157e+308))
    Assert(Same(SumOf([8.98846567431158e+307, 8.98846567431158e+307][0..2]), Inf))
}

test "sumPrecise rounding: ties to even, subnormals, sticky bits" {
    // 1 + 2^-53 is a tie below 1's successor: to even, 1. Adding 2^-1074 breaks the tie.
    Assert(Same(SumOf([1.0, 1.1102230246251565e-16][0..2]), 1.0))
    Assert(Same(SumOf([1.0, 1.1102230246251565e-16, 5e-324][0..3]), 1.0000000000000002))
    // 1 + 3 x 2^-53 is a tie between odd and even successors: up to 1 + 2^-51.
    Assert(Same(SumOf([1.0, 1.1102230246251565e-16, 2.220446049250313e-16][0..3]), 1.0000000000000004))
    // Subnormal sums are exact.
    Assert(Same(SumOf([5e-324, 5e-324][0..2]), 1e-323))
    Assert(Same(SumOf([5e-324, -5e-324][0..2]), 0.0))
    Assert(Same(SumOf([-5e-324, -5e-324, -5e-324][0..3]), -1.5e-323))
    // The least normal from two halves of it, and its negation.
    half_min := f64.FromBits(0x0008_0000_0000_0000)
    min_normal := f64.FromBits(0x0010_0000_0000_0000)
    Assert(Same(SumOf([half_min, half_min][0..2]), min_normal))
    Assert(Same(SumOf([-half_min, -half_min][0..2]), -min_normal))
    // Values whose significands straddle digit boundaries, cancelling to small results.
    Assert(Same(SumOf([4294967296.0, 1.5, -4294967296.0][0..3]), 1.5))
    Assert(Same(SumOf([-1e20, 3.0, 1e20, -0.5][0..4]), 2.5))
    // The largest finite double survives cancellation of a larger overflowing pair.
    max := 1.7976931348623157e308
    Assert(Same(SumOf([max, max, -max][0..3]), max))
    Assert(Same(SumOf([-max, -max, max][0..3]), -max))
}

test "sumPrecise carry pass keeps the sum exact" {
    // Force carry passes with negative digits in between: alternating signs over many values.
    var acc := SumPrecise.New()
    for i in 0..100000 {
        v := if i % 2 == 0 { 0.1 } else { -0.30000000000000004 }
        acc.Add(v)
    }
    // The carry pass in the middle of a run must not change the value.
    acc.Carry()
    acc.Add(1e-300)
    acc.Carry()
    acc.Add(-1e-300)
    // 50,000 x (0.1 - 0.30000000000000004) exactly, rounded once.
    var reference := SumPrecise.New()
    for _ in 0..50000 {
        reference.Add(0.1)
        reference.Add(-0.30000000000000004)
    }
    Assert(Same(acc.Result(), reference.Result()))
    Assert(Same(acc.Result(), -10000.000000000002))
}

test "sumPrecise's automatic carry pass at the digits' worst case" {
    // The largest digit a run can reach: DigitMask after a carry pass, then AddsPerCarry - 1
    // additions of at most DigitMask each. The last addition of the run must neither
    // overflow i64 (avoiding checked arithmetic panics) nor skip the carry pass.
    worst := Cast[i64](AddsPerCarry) * DigitMask
    var acc := SumPrecise.New()
    acc.state = SumState.Finite
    acc.digits[40] = worst
    acc.adds_since_carry = AddsPerCarry - 1
    // Digit 40 is worth 2^206 units of 2^-1074, so it holds (2^32 - 1) x 2^236: v itself.
    v := f64.FromBits(0x50AF_FFFF_FFE0_0000)
    acc.Add(v)
    Assert(acc.adds_since_carry == 0)
    for i in 0..Digits - 1 {
        Assert(acc.digits[i] >= 0 && acc.digits[i] <= DigitMask)
    }
    Assert(Same(acc.Result(), f64.FromBits(0x50BF_FFFF_FFE0_0000)))
}

// OracleCase is one sum: the bits of the values OracleValues[start..start + count] and of
// their exact sum rounded once to nearest-even, an infinity past the largest double.
struct OracleCase {
    start: int
    count: int
    sum: u64
}

// Exact sums from an independent oracle: Python 3's fractions.Fraction over the values, then
// float() of the Fraction, which rounds once to nearest-even (OverflowError read as an
// infinity). The first fifteen cases are chosen: the overflow tie [max, 2^970] and its
// neighbours, negative ties with and without sticky bits, the 53- to 54-bit boundary at the
// least normal; the rest are random (Python random.Random(20261125)): 2 to 10 values of
// mixed signs over binades from the subnormals to the top, some with the largest cancelled.
const OracleValues: [175]u64 = [
    0x7FEF_FFFF_FFFF_FFFF, 0x7C90_0000_0000_0000, 0x7FEF_FFFF_FFFF_FFFF, 0x7C80_0000_0000_0000,
    0x7FEF_FFFF_FFFF_FFFF, 0x7C90_0000_0000_0000, 0x8000_0000_0000_0001, 0xFFEF_FFFF_FFFF_FFFF,
    0xFC90_0000_0000_0000, 0xFFEF_FFFF_FFFF_FFFF, 0xFC90_0000_0000_0000, 0x0000_0000_0000_0001,
    0xBFF0_0000_0000_0000, 0xBCA0_0000_0000_0000, 0xBFF0_0000_0000_0001, 0xBCA0_0000_0000_0000,
    0xBFF0_0000_0000_0000, 0xBCA0_0000_0000_0000, 0x8000_0000_0000_0001, 0xBFF0_0000_0000_0000,
    0xBCA0_0000_0000_0000, 0x0000_0000_0000_0001, 0x0010_0000_0000_0000, 0x0010_0000_0000_0001,
    0x0010_0000_0000_0000, 0x0010_0000_0000_0001, 0x0000_0000_0000_0001, 0x000F_FFFF_FFFF_FFFF,
    0x0000_0000_0000_0001, 0x800F_FFFF_FFFF_FFFF, 0x8000_0000_0000_0001, 0x8000_0000_0000_0001,
    0x7FE0_0000_0000_0000, 0x7FE0_0000_0000_0000, 0xFFE0_0000_0000_0000, 0x8000_0000_0000_0001,
    0x4008_0000_0000_0000, 0x8000_0000_0000_0001, 0x43B0_0000_0000_0000, 0xC3B0_0000_0000_0000,
    0xB1E6_58EF_8569_80BB, 0x3CFF_1217_4C1D_5C6A, 0xFF00_B1F3_BE06_F2FD, 0xFDF9_0CF3_A7E3_DEEA,
    0xC21B_2829_5F1B_FB25, 0x416C_F9E4_04FB_1856, 0xC607_0D43_BABE_AB11, 0x8003_A29C_268C_A41B,
    0xBF57_015E_9819_E59F, 0xC7FF_C86B_A519_6BD0, 0xE818_9F68_EA96_E66B, 0xC4FA_6D0A_B25F_E574,
    0x7280_7A74_48DD_F357, 0xF280_7A74_48DD_F357, 0x82AC_EDAA_4563_82E3, 0x8093_EFDE_B0F9_C8E1,
    0x048B_4020_C086_1ED0, 0x000A_0104_964F_F874, 0x8827_AD7F_38B5_86C8, 0x0000_0000_0000_0000,
    0x0000_0000_0000_0000, 0x0A30_9BA5_FB33_0494, 0x6080_8095_EBE0_6462, 0xCC7C_96E5_182B_090A,
    0x4306_1B27_774D_3D0C, 0x433D_58A1_87A7_E385, 0x48ED_9BBF_D150_B955, 0x4776_A7B3_7DA9_6620,
    0x4749_31E6_51E2_BA50, 0x4A91_F684_9B8C_20BC, 0x0000_0000_0000_0000, 0x0000_0000_0000_0000,
    0x010A_E286_59BF_1B6F, 0x810A_E286_59BF_1B6F, 0xC80A_0EA4_AFAE_61A7, 0xC33C_98F9_BD51_F3FA,
    0x4339_655B_A761_CEC9, 0xC165_222C_0543_631A, 0x480A_0EA4_AFAE_61A7, 0xCA8D_1FCA_4AB6_636F,
    0xC269_E16B_02BE_9EAF, 0xC5EA_206E_57D5_3CDE, 0x45BD_7FE6_9A85_E6E5, 0x000E_53CC_6A16_4DE3,
    0x800F_5924_A8EF_A18F, 0x3AFB_24B7_7CB6_C732, 0x601D_7205_F57E_0D2B, 0xC063_94D3_385B_9BD4,
    0x047A_F310_8159_A1A9, 0x8BC1_D950_D84C_77FC, 0x0785_D5D7_BECE_2EE0, 0x46ED_EE11_2698_9E42,
    0x0005_5FD7_0C9C_903F, 0xC36C_E13C_0295_106E, 0x8009_8BBF_03AF_DE7E, 0xC707_EC49_DEA3_F9EF,
    0xC270_F9A0_CE67_0DCD, 0xF875_9787_F963_18CC, 0xF845_797E_A57D_A91C, 0xF867_9531_24A5_A844,
    0x786B_D094_A82E_D9E4, 0x7846_DDCF_0E87_0C41, 0x7844_7BA2_7C88_9980, 0x783C_B957_406F_6E63,
    0xDF67_E3FA_2A33_78B9, 0xF8D3_FAEA_48B4_A104, 0xFD70_2CE2_1D9A_A836, 0x8008_BDD4_8BE4_0862,
    0xFE4C_6E9D_44F7_C9A9, 0xFD2A_DA02_7C03_2DF6, 0x7BE5_7283_21A9_249B, 0x7FC5_8DBE_066F_B033,
    0x7DB5_745A_D936_FB55, 0x7FD1_18F1_EE7A_7788, 0x7A65_54FB_7B61_F844, 0xEE34_C1B3_8111_044D,
    0xE2C0_8902_E849_3097, 0xE027_1C6F_4D32_82E4, 0x7E5A_0F95_8DEF_E82B, 0xE219_AD3E_BB25_B799,
    0x569B_DB80_09D7_BCFA, 0xD6E4_17D1_4BBE_26BE, 0xB0C3_2590_F88A_F902, 0x2EBC_3C98_5A37_B533,
    0x30DE_404F_FA25_D12F, 0xAF80_7102_1373_2F31, 0xAD32_7C96_217D_5679, 0x0003_3DC8_EED4_9481,
    0xB034_D71B_6F1C_C6CA, 0x000A_8FB3_6B1B_FC94, 0xD366_A3F0_076E_73C4, 0x52C6_9DAF_F489_8393,
    0x800E_C4B6_6EC6_0BA0, 0x800D_03FB_AEE5_2C56, 0xD554_57AF_589F_2CB5, 0x5554_57AF_589F_2CB5,
    0x308A_2E81_BE12_EA3A, 0x2F49_A5AC_F877_0DA8, 0xBEF5_717B_7B6E_964F, 0xBD35_CB07_AAF9_0C89,
    0xF89A_95A4_BE37_4C1B, 0x7FE4_310C_6ADC_4156, 0xF8F7_A517_5C70_306F, 0xFA0D_745D_26C2_2D6E,
    0x7E2C_C9AD_BC5C_D3C4, 0xFE6F_CC20_A5C6_7837, 0x7BBA_703A_2601_7CA4, 0xB221_3517_CDDE_418E,
    0xCE7A_7612_DD3D_79F4, 0xD724_1DA2_F9E7_E92C, 0xDF0A_D999_5BBD_3AFD, 0x3C57_0130_3029_DC71,
    0x3C5B_C327_82CD_67AD, 0x43A2_2008_14EE_5BF3, 0x4065_D092_4C12_0414, 0x8006_C4F0_67C9_8D93,
    0x4022_36E7_8F11_2C48, 0x4142_5EB7_2394_C818, 0xC703_32E1_D4D9_9B91, 0xC3A1_C7B8_E104_3D37,
    0x4626_0AB1_F4A0_79EC, 0x8001_86A8_05E0_8F32, 0x000E_EA48_06F6_0F94, 0xBD72_A7BB_70EC_2BA9,
    0x4423_8495_E343_4522, 0xC4DF_F72E_47D2_5071, 0x7BB3_A907_1156_7600, 0xFBA5_A9C2_ACDC_0810,
    0x805C_CC95_BE7E_A2F9, 0x000B_871F_EDEC_5C31, 0x806E_7D5F_4F90_6171, 0x801E_1577_C328_F3F5,
    0x0050_9720_E72A_BA72, 0x0002_1ED9_13D9_573D, 0x804D_5277_59C2_5CD9,
]

const OracleCases: [45]OracleCase = [
    OracleCase(start: 0, count: 2, sum: 0x7FF0_0000_0000_0000),
    OracleCase(start: 2, count: 2, sum: 0x7FEF_FFFF_FFFF_FFFF),
    OracleCase(start: 4, count: 3, sum: 0x7FEF_FFFF_FFFF_FFFF),
    OracleCase(start: 7, count: 2, sum: 0xFFF0_0000_0000_0000),
    OracleCase(start: 9, count: 3, sum: 0xFFEF_FFFF_FFFF_FFFF),
    OracleCase(start: 12, count: 2, sum: 0xBFF0_0000_0000_0000),
    OracleCase(start: 14, count: 2, sum: 0xBFF0_0000_0000_0002),
    OracleCase(start: 16, count: 3, sum: 0xBFF0_0000_0000_0001),
    OracleCase(start: 19, count: 3, sum: 0xBFF0_0000_0000_0000),
    OracleCase(start: 22, count: 2, sum: 0x0020_0000_0000_0000),
    OracleCase(start: 24, count: 3, sum: 0x0020_0000_0000_0001),
    OracleCase(start: 27, count: 2, sum: 0x0010_0000_0000_0000),
    OracleCase(start: 29, count: 3, sum: 0x8010_0000_0000_0001),
    OracleCase(start: 32, count: 4, sum: 0x7FE0_0000_0000_0000),
    OracleCase(start: 36, count: 4, sum: 0x4008_0000_0000_0000),
    OracleCase(start: 40, count: 2, sum: 0x3CFF_1217_4C1D_5C6A),
    OracleCase(start: 42, count: 2, sum: 0xFF00_B200_4480_C6EF),
    OracleCase(start: 44, count: 6, sum: 0xC7FF_C86B_A547_8657),
    OracleCase(start: 50, count: 4, sum: 0xE818_9F68_EA96_E66B),
    OracleCase(start: 54, count: 7, sum: 0x8827_AD7F_38B5_86C8),
    OracleCase(start: 61, count: 2, sum: 0x6080_8095_EBE0_6462),
    OracleCase(start: 63, count: 7, sum: 0xCC7C_96E5_17E3_2EF8),
    OracleCase(start: 70, count: 4, sum: 0x0000_0000_0000_0000),
    OracleCase(start: 74, count: 5, sum: 0xC309_9CF0_B4C9_B489),
    OracleCase(start: 79, count: 4, sum: 0xCA8D_1FCA_4AB6_636F),
    OracleCase(start: 83, count: 5, sum: 0x601D_7205_F57E_0D2B),
    OracleCase(start: 88, count: 3, sum: 0x8BC1_D950_D84C_77FC),
    OracleCase(start: 91, count: 6, sum: 0xC700_70C5_94FD_D25F),
    OracleCase(start: 97, count: 7, sum: 0xF86D_E484_CDCA_9302),
    OracleCase(start: 104, count: 4, sum: 0xFD70_2CE2_1D9A_A836),
    OracleCase(start: 108, count: 6, sum: 0x7FDB_DFD0_E380_5ABA),
    OracleCase(start: 114, count: 8, sum: 0x7E5A_0F95_8DEF_E82B),
    OracleCase(start: 122, count: 4, sum: 0x30D4_AD86_FA5F_5338),
    OracleCase(start: 126, count: 3, sum: 0xB034_D71B_6F1C_C6DC),
    OracleCase(start: 129, count: 7, sum: 0xD366_9E48_9B71_5163),
    OracleCase(start: 136, count: 2, sum: 0x308A_2E83_586D_B9C1),
    OracleCase(start: 138, count: 2, sum: 0xBEF5_717B_7CCB_46CA),
    OracleCase(start: 140, count: 6, sum: 0x7FE4_310C_4CDC_BB8C),
    OracleCase(start: 146, count: 3, sum: 0x7BBA_703A_2601_7CA4),
    OracleCase(start: 149, count: 2, sum: 0xDF0A_D999_5BBD_3AFD),
    OracleCase(start: 151, count: 2, sum: 0x3C69_622B_D97B_A20F),
    OracleCase(start: 153, count: 5, sum: 0x43A2_2008_14EE_A56F),
    OracleCase(start: 158, count: 8, sum: 0xC703_3289_AA15_C7A7),
    OracleCase(start: 166, count: 2, sum: 0x7BA1_A84B_75D0_E3F0),
    OracleCase(start: 168, count: 7, sum: 0x8076_3819_C3DB_0377),
]

test "sumPrecise matches an exact rational oracle" {
    for c in OracleCases {
        var acc := SumPrecise.New()
        for i in c.start..c.start + c.count {
            acc.Add(f64.FromBits(OracleValues[i]))
        }
        Assert(acc.Result().Bits() == c.sum)
    }
}

test "sumPrecise's accumulator is the 560 bytes its comment states" {
    Assert(SizeOf[SumPrecise]() == 560)
}
