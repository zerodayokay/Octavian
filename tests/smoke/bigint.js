// Smoke (L3-BG1b): BigInt constructor, prototype methods, and BigInt.asIntN / BigInt.asUintN.
// expect-exit: 0
// expect-stdout: function 1 true true
// expect-stdout: 0 2 2
// expect-stdout: bigint 123456789012345678901234567890 -42 255
// expect-stdout: 2a 11111111 -1 255
// expect-stdout: new TypeError
// expect-stdout: radix RangeError
// expect-stdout: float RangeError
// expect-stdout: badstr SyntaxError
print(typeof BigInt, BigInt.length, BigInt.prototype.constructor === BigInt,
    Object.getPrototypeOf(BigInt.prototype) === Object.prototype);
print(BigInt.prototype.toString.length, BigInt.asIntN.length, BigInt.asUintN.length);

var big = BigInt("123456789012345678901234567890");
var neg = BigInt(-42);
var hex = BigInt("0xff");
print(typeof big, big.toString(), neg.toString(), hex.valueOf().toString());
print(BigInt(42).toString(16), BigInt(255).toString(2),
    BigInt.asIntN(8, BigInt(255)).toString(), BigInt.asUintN(8, BigInt(-1)).toString());

try {
    new BigInt(1);
    print("new", "no throw");
} catch (e) {
    print("new", e.name);
}
try {
    BigInt(10).toString(1);
    print("radix", "no throw");
} catch (e) {
    print("radix", e.name);
}
try {
    BigInt(1.5);
    print("float", "no throw");
} catch (e) {
    print("float", e.name);
}
try {
    BigInt("not-a-bigint");
    print("badstr", "no throw");
} catch (e) {
    print("badstr", e.name);
}
