// Number conversions and integer operators (diff-tests seed; 13-builtins.md section 3).
var xs = [0, -0, 1e21, 1e-7, 123456789012345680000, 0.1 + 0.2, 1 / 3, -1.5e-10, 2 ** 53 + 2, 5e-324, 1.7976931348623157e308, NaN, Infinity, -Infinity];
print(xs.map(String).join(" "));
print(xs.map(function (x) { return x | 0; }).join(" "));
print(xs.map(function (x) { return x >>> 0; }).join(" "));
print((1234.5678).toFixed(2), (0.000001).toFixed(7), (-1.5).toFixed(0), (1e21).toFixed(2), (25).toPrecision(1), (123.456).toExponential(3));
print(parseInt("  42px"), parseInt("0x1F"), parseInt("z", 36), parseFloat("3.25e2xyz"), Number(""), Number(" 12 "), Number("1_0"), +"0b101", +"0o17");
print(Math.imul(0x7fffffff, 3), Math.clz32(1), Math.fround(5.05), Math.round(-2.5), Math.round(2.5), Math.trunc(-4.7), Math.sign(-0), Math.sqrt(2));
print(7 % -3, -7 % 3, 5.5 % 2, 1 << 31, -1 >>> 28, -8 >> 1, ~5, 2 ** -1);
print(Number.MAX_SAFE_INTEGER + 2, Number.isInteger(5.0), Number.isSafeInteger(2 ** 53), Object.is(-0, 0), (-0).toString(), 1 / -0);
var acc = 0x7ffffff0;
for (var i = 0; i < 40; i++) acc = acc + i;
print(acc, acc | 0, typeof acc);
