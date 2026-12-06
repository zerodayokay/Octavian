// Why: Verify the `Math` `runtime.NativeFn` wrappers end to end through `runtime.Call` over real argument frames.
// What: `TestNatives`, `UnaryBody`, `SymbolThrowsBody`, `BinaryBody`, `NaryBody`, `SumPreciseErrorBody`, and six `test` blocks.
// How: Tests `ToNumber`/`ToUint32` argument coercion, Symbol `TypeError` short-circuiting, n-ary edge cases, `Math.sumPrecise` coercibility, and `IntegerOrInfinity`.

import oct_heap.word
import oct_object.string
import runtime
import std.math

/// The cluster's natives in these tests; the indexes below name them.
const TestNatives: [12]runtime.NativeFn = [MathAbs, MathMax, MathMin, MathHypot, MathPow, MathRound, MathClz32, MathImul, MathFround, MathAtan2, MathSumPrecise, MathFloor]
const NAbs: u32 = 0
const NMax: u32 = 1
const NMin: u32 = 2
const NHypot: u32 = 3
const NPow: u32 = 4
const NRound: u32 = 5
const NClz32: u32 = 6
const NImul: u32 = 7
const NFround: u32 = 8
const NAtan2: u32 = 9
const NSumPrecise: u32 = 10
const NFloor: u32 = 11
const NoArgs: [0]word.Value = []

/// One-argument functions coerce with ToNumber: a Number, a String, a Boolean, null and undefined.
UnaryBody(env: mut runtime.Env, ck: mut string.Checks) {
    ck.That(NumIs(CallNative(env, NAbs, [word.Box(-2.5)][..]), 2.5))
    ck.That(NumIs(CallNative(env, NAbs, [word.Box(-0.0)][..]), 0.0))
    ck.That(NumIs(CallNative(env, NAbs, [Str(env, "  -7 ")][..]), 7.0))
    ck.That(NumIs(CallNative(env, NAbs, [Str(env, "0x10")][..]), 16.0))
    ck.That(NumIs(CallNative(env, NAbs, [Str(env, "abc")][..]), math.Nan))
    ck.That(NumIs(CallNative(env, NAbs, [word.True][..]), 1.0))
    ck.That(NumIs(CallNative(env, NAbs, [word.Null][..]), 0.0))
    // A missing argument is undefined, whose Number is NaN.
    ck.That(NumIs(CallNative(env, NAbs, NoArgs[..]), math.Nan))
    ck.That(NumIs(CallNative(env, NFloor, [word.Box(-0.5)][..]), -1.0))
    // Math.round: a tie goes toward +inf, and (-0.5, 0) gives -0.
    ck.That(NumIs(CallNative(env, NRound, [word.Box(2.5)][..]), 3.0))
    ck.That(NumIs(CallNative(env, NRound, [word.Box(-2.5)][..]), -2.0))
    ck.That(NumIs(CallNative(env, NRound, [word.Box(-0.25)][..]), -0.0))
    ck.That(NumIs(CallNative(env, NFround, [word.Box(5.5)][..]), 5.5))
    ck.That(NumIs(CallNative(env, NFround, [word.Box(1.0e300)][..]), math.Inf))
}

test "L1-76 Math one-argument builtins coerce with ToNumber and give the core's bits" (sys: &System) {
    Assert(try WithEnv(sys, UnaryBody))
}

/// A Symbol argument is a TypeError from ToNumber, thrown as an Error object.
ThrowBody(env: mut runtime.Env, ck: mut string.Checks) {
    sym := word.EncodeSymbolUnchecked(1)
    ck.That(Threw(&*env, CallNative(env, NAbs, [sym][..])))
    // Math.max stops at the first throw: no Number comes back.
    ck.That(Threw(&*env, CallNative(env, NMax, [word.Box(1.0), sym, word.Box(2.0)][..])))
}

test "L1-76 ToNumber of a Symbol throws a TypeError" (sys: &System) {
    Assert(try WithEnv(sys, ThrowBody))
}

/// Two-argument functions take both arguments in order; Math.pow keeps ECMAScript's NaN rows.
BinaryBody(env: mut runtime.Env, ck: mut string.Checks) {
    ck.That(NumIs(CallNative(env, NPow, [word.BoxInt32(2), word.BoxInt32(10)][..]), 1024.0))
    ck.That(NumIs(CallNative(env, NPow, [word.BoxInt32(1), word.Box(math.Inf)][..]), math.Nan))
    ck.That(NumIs(CallNative(env, NAtan2, [word.Box(0.0), word.Box(-0.0)][..]), math.Pi))
    // clz32 and imul convert with ToUint32: -1 is 0xFFFFFFFF, 2^32 + 1 is 1.
    ck.That(NumIs(CallNative(env, NClz32, [word.BoxInt32(-1)][..]), 0.0))
    ck.That(NumIs(CallNative(env, NClz32, [word.Box(4294967297.0)][..]), 31.0))
    ck.That(NumIs(CallNative(env, NClz32, NoArgs[..]), 32.0))
    ck.That(NumIs(CallNative(env, NImul, [word.Box(4294967295.0), word.BoxInt32(5)][..]), -5.0))
    ck.That(NumIs(CallNative(env, NImul, [word.BoxInt32(0x7FFF_FFFF), word.BoxInt32(2)][..]), -2.0))
}

test "L1-76 Math two-argument builtins: pow, atan2, clz32 and imul" (sys: &System) {
    Assert(try WithEnv(sys, BinaryBody))
}

/// The n-ary functions: max and min with no argument, NaN and the zeros; hypot's infinity over NaN.
NaryBody(env: mut runtime.Env, ck: mut string.Checks) {
    ck.That(NumIs(CallNative(env, NMax, NoArgs[..]), -math.Inf))
    ck.That(NumIs(CallNative(env, NMin, NoArgs[..]), math.Inf))
    ck.That(NumIs(CallNative(env, NMax, [word.Box(-0.0), word.Box(0.0)][..]), 0.0))
    ck.That(NumIs(CallNative(env, NMin, [word.Box(0.0), word.Box(-0.0)][..]), -0.0))
    ck.That(NumIs(CallNative(env, NMax, [word.BoxInt32(3), Str(env, "9"), word.BoxInt32(4)][..]), 9.0))
    ck.That(NumIs(CallNative(env, NMax, [word.BoxInt32(3), word.Undefined, word.BoxInt32(4)][..]), math.Nan))
    ck.That(NumIs(CallNative(env, NHypot, [word.BoxInt32(3), word.BoxInt32(4)][..]), 5.0))
    ck.That(NumIs(CallNative(env, NHypot, [word.Undefined, word.Box(-math.Inf)][..]), math.Inf))
    ck.That(NumIs(CallNative(env, NHypot, NoArgs[..]), 0.0))
    ck.That(NumIs(CallNative(env, NHypot, [word.BoxInt32(1), word.BoxInt32(2), word.BoxInt32(2)][..]), 3.0))
}

test "L1-76 Math n-ary builtins: max, min and hypot" (sys: &System) {
    Assert(try WithEnv(sys, NaryBody))
}

/// Math.sumPrecise refuses undefined with a TypeError before it reaches the iterator protocol.
SumPreciseBody(env: mut runtime.Env, ck: mut string.Checks) {
    ck.That(Threw(&*env, CallNative(env, NSumPrecise, NoArgs[..])))
}

test "L1-76 Math.sumPrecise requires an object-coercible argument" (sys: &System) {
    Assert(try WithEnv(sys, SumPreciseBody))
}

test "ToIntegerOrInfinity's core truncates and gives +0 for zeros and NaN" {
    Assert(IntegerOrInfinity(math.Nan).Bits() == 0)
    Assert(IntegerOrInfinity(-0.0).Bits() == 0)
    Assert(IntegerOrInfinity(-0.5).Bits() == 0)
    Assert(IntegerOrInfinity(1.9) == 1.0)
    Assert(IntegerOrInfinity(-1.9) == -1.0)
    Assert(IntegerOrInfinity(-math.Inf) == -math.Inf)
}
