// Why: Registers `FuzzNumconv` with `std.testing` and verifies that the `std.big` reference models reject planted wrong outputs.
// What: `numconv` fuzz test and self-tests for `ModelCheckStringToNumber`, `ModelCheckParseFloat`, `ModelCheckParseInt`, `ModelCheckToString`, `ModelCheckToFixed`, `ModelCheckToExponential`, `ModelCheckToPrecision`, and `ModelCheckRadix`.
// How: Exercises known tie-breaking, subnormal underflow, overflow, and exponent-cap cases to confirm the oracle never accepts bad conversions or exhausts `NumconvHeapBytes`.

import std.math
import std.mem
import std.testing

test "numconv" {
    testing.Fuzz(FuzzNumconv)
}

test "numconv model StringToNumber accepts correct results and rejects wrong ones" (sys: &System) {
    a := sys.arena
    Assert(ModelCheckStringToNumber(a, "0.1", 0.1).Must())
    Assert(!ModelCheckStringToNumber(a, "0.1", f64.FromBits(0.1.Bits() + 1)).Must())
    Assert(!ModelCheckStringToNumber(a, "0.1", f64.FromBits(0.1.Bits() - 1)).Must())
    // The halfway point between 1 and its successor rounds to the even 1.
    Assert(ModelCheckStringToNumber(a, "1.00000000000000011102230246251565404236316680908203125", 1.0).Must())
    Assert(!ModelCheckStringToNumber(a, "1.00000000000000011102230246251565404236316680908203125", f64.FromBits(0x3FF0_0000_0000_0001)).Must())
    // Just above the halfway point rounds up.
    Assert(ModelCheckStringToNumber(a, "1.000000000000000111022302462515654042363166809082031251", f64.FromBits(0x3FF0_0000_0000_0001)).Must())
    // Signed zeros, underflow at 2^-1075 (ties to the even zero), overflow from (2^54 - 1) * 2^970.
    Assert(ModelCheckStringToNumber(a, " -0 ", -0.0).Must())
    Assert(!ModelCheckStringToNumber(a, "-0", 0.0).Must())
    Assert(ModelCheckStringToNumber(a, "2.4703282292062327208828439643411068618252990130716238221279284125033775363510437593264991818081799618989828234772285886546332835517796989819938739800539093906315035659515570226392290858392449105184435931802849936536152500319370457678249219365623669863658480757001585769269903706311928279558551332927834338409351978015531246597263579574622766465272827220056374006485499977096599470454020828166226237857393450736339007967761930577506740176324673600968951340535537458516661134223766678604162159680461914467291840300530057530849048765391711386591646239524912623653881879636239373280423891018672348497668235089863388587925628302755995657524455507255189313690836254779186948667994968324049705821028513185451396213837722826145437693412532098591327667236328125e-324", 0.0).Must())
    max := f64.FromBits(0x7FEF_FFFF_FFFF_FFFF)
    Assert(ModelCheckStringToNumber(a, "1.7976931348623159e308", math.Inf).Must())
    Assert(!ModelCheckStringToNumber(a, "1.7976931348623159e308", max).Must())
    // 1.79769313486231580793...e308 is the midpoint; ...158e308 lies below it.
    Assert(ModelCheckStringToNumber(a, "1.7976931348623158e308", max).Must())
    Assert(!ModelCheckStringToNumber(a, "1.7976931348623158e308", math.Inf).Must())
    // Grammar: white space of every class, hex, NaN for anything else.
    Assert(ModelCheckStringToNumber(a, "\u{FEFF}\u{3000} 0x1F \u{2029}", 31.0).Must())
    Assert(ModelCheckStringToNumber(a, "+0x1F", math.Nan).Must())
    Assert(ModelCheckStringToNumber(a, "1e", math.Nan).Must())
    Assert(!ModelCheckStringToNumber(a, "1e", 1.0).Must())
    Assert(ModelCheckStringToNumber(a, "", 0.0).Must())
    Assert(ModelCheckStringToNumber(a, "-Infinity", -math.Inf).Must())
    Assert(ModelCheckStringToNumber(a, "1e999999999999999999", math.Inf).Must())
    Assert(ModelCheckStringToNumber(a, "1e-999999999999999999", 0.0).Must())
    Assert(ModelCheckStringToNumber(a, "0b101", 5.0).Must())
    Assert(ModelCheckStringToNumber(a, "0O17", 15.0).Must())
    Assert(ModelCheckStringToNumber(a, "0x", math.Nan).Must())
    Assert(!ModelCheckStringToNumber(a, "0x", 0.0).Must())
}

test "numconv model parseFloat and parseInt accept correct results and reject wrong ones" (sys: &System) {
    a := sys.arena
    Assert(ModelCheckParseFloat(a, "  1.5e+x", 1.5).Must())
    Assert(!ModelCheckParseFloat(a, "  1.5e+x", 15.0).Must())
    Assert(ModelCheckParseFloat(a, "-.5.5", -0.5).Must())
    Assert(ModelCheckParseFloat(a, "Infinityx", math.Inf).Must())
    Assert(ModelCheckParseFloat(a, ".", math.Nan).Must())
    Assert(ModelCheckParseFloat(a, "-Infinity1", -math.Inf).Must())
    Assert(!ModelCheckParseFloat(a, "-Infinity1", math.Inf).Must())
    Assert(ModelCheckParseFloat(a, "-1e400x", -math.Inf).Must())
    Assert(ModelCheckParseFloat(a, "-1e-400x", -0.0).Must())
    Assert(!ModelCheckParseFloat(a, "-1e-400x", 0.0).Must())
    Assert(ModelCheckParseInt(a, "-0", 10, -0.0).Must())
    Assert(!ModelCheckParseInt(a, "-0", 10, 0.0).Must())
    Assert(ModelCheckParseInt(a, "0x1g", 0, 1.0).Must())
    Assert(ModelCheckParseInt(a, "0x1g", 10, 0.0).Must())
    Assert(ModelCheckParseInt(a, "zz", 36, 1295.0).Must())
    Assert(ModelCheckParseInt(a, "9007199254740993", 10, 9007199254740992.0).Must())
    Assert(!ModelCheckParseInt(a, "9007199254740993", 10, 9007199254740994.0).Must())
    Assert(ModelCheckParseInt(a, "1", 37, math.Nan).Must())
    Assert(ModelCheckParseInt(a, " +Zz", 36, 1295.0).Must())
    Assert(ModelCheckParseInt(a, "0x", 16, math.Nan).Must())
    Assert(ModelCheckParseInt(a, "0x10", 8, 0.0).Must())
}

test "numconv model toString accepts the shortest nearest layout and rejects others" (sys: &System) {
    a := sys.arena
    Assert(ModelCheckToString(a, 0.1, "0.1").Must())
    // Rounds back to 0.1 but is not the shortest.
    Assert(!ModelCheckToString(a, 0.1, "0.10000000000000001").Must())
    // Shortest but in the wrong layout.
    Assert(!ModelCheckToString(a, 0.1, "1e-1").Must())
    Assert(ModelCheckToString(a, 1e21, "1e+21").Must())
    Assert(!ModelCheckToString(a, 1e21, "1000000000000000000000").Must())
    Assert(ModelCheckToString(a, -1.5e-7, "-1.5e-7").Must())
    Assert(ModelCheckToString(a, 5e-324, "5e-324").Must())
    // 2^-1074 is also read back from 4e-324, but 5e-324 is nearer (note 2).
    Assert(!ModelCheckToString(a, 5e-324, "4e-324").Must())
    Assert(ModelCheckToString(a, -0.0, "0").Must())
}

test "numconv model toFixed toExponential toPrecision accept correct results and reject wrong ones" (sys: &System) {
    a := sys.arena
    // 1.005 is below 1.005 exactly, so it rounds down; 0.5 ties up.
    Assert(ModelCheckToFixed(a, 1.005, 2, "1.00", "1.005").Must())
    Assert(!ModelCheckToFixed(a, 1.005, 2, "1.01", "1.005").Must())
    Assert(ModelCheckToFixed(a, 0.5, 0, "1", "0.5").Must())
    Assert(!ModelCheckToFixed(a, 0.5, 0, "0", "0.5").Must())
    Assert(ModelCheckToFixed(a, -0.0001, 2, "-0.00", "-0.0001").Must())
    Assert(ModelCheckToFixed(a, 0.05, 3, "0.050", "0.05").Must())
    Assert(!ModelCheckToFixed(a, 0.05, 3, "0.05", "0.05").Must())
    Assert(ModelCheckToFixed(a, 1e21, 2, "1e+21", "1e+21").Must())
    Assert(ModelCheckToExponential(a, 125.0, 1, true, "1.3e+2").Must())
    Assert(!ModelCheckToExponential(a, 125.0, 1, true, "1.2e+2").Must())
    Assert(ModelCheckToExponential(a, 0.0, 2, true, "0.00e+0").Must())
    Assert(ModelCheckToExponential(a, 123.456, 0, false, "1.23456e+2").Must())
    Assert(!ModelCheckToExponential(a, 123.456, 0, false, "1.234560e+2").Must())
    Assert(ModelCheckToPrecision(a, 123.456, 4, "123.5").Must())
    Assert(!ModelCheckToPrecision(a, 123.456, 4, "1.235e+2").Must())
    Assert(ModelCheckToPrecision(a, 0.00000123, 2, "0.0000012").Must())
    Assert(ModelCheckToPrecision(a, 1.23e-7, 2, "1.2e-7").Must())
    Assert(ModelCheckToPrecision(a, 123456.0, 2, "1.2e+5").Must())
    Assert(ModelCheckToPrecision(a, -0.0, 3, "0.00").Must())
    // An exponent one too high with digits 1 and zeros is nearest on its own grid but not overall;
    // a real carry (9.96 to two digits) must still pass.
    Assert(!ModelCheckToExponential(a, 9.6, 1, true, "1.0e+1").Must())
    Assert(ModelCheckToExponential(a, 9.6, 1, true, "9.6e+0").Must())
    Assert(ModelCheckToExponential(a, 9.96, 1, true, "1.0e+1").Must())
    Assert(!ModelCheckToPrecision(a, 9.6, 2, "10").Must())
    Assert(ModelCheckToPrecision(a, 9.96, 2, "10").Must())
    // Ties go to the larger n in toPrecision too.
    Assert(ModelCheckToPrecision(a, 2.5, 1, "3").Must())
    Assert(!ModelCheckToPrecision(a, 2.5, 1, "2").Must())
    Assert(ModelCheckToPrecision(a, 0.125, 2, "0.13").Must())
    // toExponential() is the nearest of its shortest forms, as toString is.
    Assert(ModelCheckToExponential(a, 5e-324, 0, false, "5e-324").Must())
    Assert(!ModelCheckToExponential(a, 5e-324, 0, false, "4e-324").Must())
}

test "numconv model radix toString accepts exact shortest digits and rejects others" (sys: &System) {
    a := sys.arena
    Assert(ModelCheckRadix(a, 10.25, 2, "1010.01").Must())
    Assert(!ModelCheckRadix(a, 10.25, 2, "1010.010").Must())
    Assert(!ModelCheckRadix(a, 10.25, 2, "1011.01").Must())
    Assert(ModelCheckRadix(a, -255.0, 16, "-ff").Must())
    Assert(!ModelCheckRadix(a, -255.0, 16, "-FF").Must())
    // 0.1 in base 3: the shortest fraction that reads back is accepted, a longer one is not.
    s := NumberToRadixString(a, 0.1, 3).Must()
    Assert(ModelCheckRadix(a, 0.1, 3, s).Must())
    t := ModelConcat(a, s, "1").Must()
    Assert(!ModelCheckRadix(a, 0.1, 3, t).Must())
    // 2^60: exact integer part, not the trailing zeros from step 5's fewest digits.
    Assert(ModelCheckRadix(a, 1152921504606846976.0, 36, "8rc4kbdvss1s").Must())
    Assert(!ModelCheckRadix(a, 1152921504606846976.0, 36, "8rc4kbdvss00").Must())
    // 2^50 + 0.25 in radix 7: the fractions .1 and .2 both read back, and .2 is the nearer.
    Assert(ModelCheckRadix(a, 1125899906842624.25, 7, "456103404165206614.2").Must())
    Assert(!ModelCheckRadix(a, 1125899906842624.25, 7, "456103404165206614.1").Must())
    // 2^51 + 1.5 in radix 3: .1 and .2 are exactly as near, and either tie-break is accepted.
    Assert(ModelCheckRadix(a, 2251799813685249.5, 3, "101221021221221220201002022002200.1").Must())
    Assert(ModelCheckRadix(a, 2251799813685249.5, 3, "101221021221221220201002022002200.2").Must())
}

test "numconv model rejects an output exponent no double has before any power of ten" {
    // On the fuzz target's own heap: a model that computed 10^999999999 would run out of it.
    var buf: [NumconvHeapBytes]u8 = [0; NumconvHeapBytes]
    fh := mem.FixedHeap.New(mut buf[0..NumconvHeapBytes])
    var a := try Arena.NewIn(fh.Alloc())
    defer a.Free()
    Assert(!(try ModelCheckToString(&a, 1.0, "1e+999999999")))
    Assert(!(try ModelCheckToExponential(&a, 1.0, 0, true, "1e+999999999")))
    Assert(!(try ModelCheckToExponential(&a, 1.0, 0, false, "1e+999999999")))
    Assert(!(try ModelCheckToPrecision(&a, 1.0, 1, "1e-999999999")))
    // The extreme exponents of real doubles still pass the bound.
    Assert(try ModelCheckToExponential(&a, 5e-324, 0, false, "5e-324"))
    Assert(try ModelCheckToString(&a, 1.7976931348623157e308, "1.7976931348623157e+308"))
}
