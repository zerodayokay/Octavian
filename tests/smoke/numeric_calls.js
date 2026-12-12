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
