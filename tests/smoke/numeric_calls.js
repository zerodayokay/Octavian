// Why: Guarded numeric builtins must still observe JS replacement and conversion.
// What: Overflow, negative zero, coercion order, non-numbers and wrong arity.
// How: Warm each call site on numbers before changing the input or callee.
// expect-exit: 0
// expect-stdout: numeric calls ok
function check(ok, name) { if (!ok) throw Error(name); }
function mul(a, b) { return Math.imul(a, b); }
function missing(x) { return Number.isNaN(x); }
const product = Math.imul;
function alias(a, b) { return product(a, b); }
function short(a) { return Math.imul(a); }
function extra(x, y) { return Number.isNaN(x, y); }
for (let i = 0; i < 20000; ++i) {
    check(mul(i, -17) === i * -17, "signed");
    check(alias(i, 2147483647) === (((i & 1) << 31) - i | 0), "wrap");
    check(missing(i & 1 ? NaN : i) === Boolean(i & 1), "NaN");
    check(short(i) === 0 && extra(i, NaN) === false, "arity");
}
check(Object.is(mul(-1, 0), 0) && Object.is(mul(-0, 3), 0), "zero");
check(mul(-2147483648, -1) === -2147483648, "overflow");
check(alias(-4294967297.75, 3.5) === -3, "truncate");
let order = "";
const left = {valueOf() { order += "L"; return -4; }};
const right = {valueOf() { order += "R"; return "3"; }};
check(!missing(left) && !missing(undefined) && !missing("NaN") && !missing(0n), "no conversion");
check(mul(left, right) === -12 && order === "LR", "order");
let caught = false;
try { alias(2n, right); } catch (e) { caught = e instanceof TypeError; }
check(caught && order === "LR", "throw once");
// The same site sees small integers, raw doubles, and values outside
// signed 64-bit range. Check exact low bits without another bitwise cast.
function low(x) { return x | 0; }
function mixed(x, y) { return x * y ^ 127; }
function reversed(x, y) { return y & (x * -3); }
for (let i = 0; i < 20000; ++i) {
    const x = i & 1 ? 1 : 4294967297.25;
    check(low(x) === 1 && mixed(x, 2) === 125 && reversed(x, 255) === 253, "mixed");
}
for (const [x, expected] of [
    [2147483647.99, 2147483647], [2147483648, -2147483648],
    [-2147483648, -2147483648], [-2147483649.5, 2147483647],
    [4294967296.75, 0], [-4294967296.75, 0], [-(2 ** 53 - 1), 1],
    [2 ** 53 - 1, -1], [2 ** 63 - 2048, -2048], [2 ** 63 + 2048, 2048],
    [-(2 ** 63), 0], [-(2 ** 63) - 2048, -2048], [2 ** 80 + 2 ** 28, 2 ** 28],
    [2 ** 84, 0], [-0, 0], [NaN, 0], [Infinity, 0], [-Infinity, 0]
]) check(Object.is(low(x), expected), "truncate " + x);
check(mixed(left, right) === -117 && order === "LRLR", "multiply before conversion");
check(low(right) === 3 && order === "LRLRR", "conversion");
function amount(a, b) { return a * b; }
function weighted(a) { return ((a | 0) * -4194304) | 0; }
function rounded(a) { return (4194305 * (a | 0)) | 0; }
for (let i = 0; i < 20000; ++i) {
    check(amount(i, 3) === i + i + i, "positive product");
    check(weighted(i) === Math.imul(i, -4194304), "exact product");
    check(rounded(i) === Math.imul(i, 4194305), "small product");
}
check(weighted(-2147483647) === -4194304, "largest exact factor");
check(rounded(2147483647) === 2143289344, "rounded before truncation");
check(Object.is(amount(0, 0), 0) && Object.is(amount(0, -2), -0), "left zero");
check(Object.is(amount(-2, 0), -0) && Object.is(amount(-2, -3), 6), "right zero");
check(amount(-65536, 65536) === -4294967296, "overflow with zero low word");
function replaceCalls() { return Math.imul(7, 6) + Number.isNaN(0); }
for (let j = 0; j < 20000; ++j) check(replaceCalls() === 42, "warm");
const original = Number.isNaN;
try {
    Math.imul = (a, b) => a - b;
    Number.isNaN = () => true;
    check(replaceCalls() === 2 && alias(7, 6) === 42, "new functions");
} finally {
    Math.imul = product;
    Number.isNaN = original;
}
check(replaceCalls() === 42, "restored");
print("numeric calls ok");
