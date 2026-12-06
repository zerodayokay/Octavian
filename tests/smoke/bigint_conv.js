// Smoke (L3-67): BigInt ToBoolean, ToString, ToObject, and Symbol.toStringTag via Object.prototype.toString.
// expect-exit: 0
// expect-stdout: bool false true true
// expect-stdout: str 0 -42 123456789012345678901234567890
// expect-stdout: obj object true true [object BigInt]
print("bool", Boolean(BigInt(0)), Boolean(BigInt(1)), Boolean(BigInt(-1)));
print("str", String(BigInt(0)), "" + BigInt(-42), String(BigInt("123456789012345678901234567890")));
var wrapped = Object(BigInt(7));
print("obj", typeof wrapped, wrapped instanceof BigInt, wrapped.valueOf() === BigInt(7), Object.prototype.toString.call(BigInt(7)));
