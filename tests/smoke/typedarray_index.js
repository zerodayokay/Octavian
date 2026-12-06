// Smoke (L3-runtime): ShapeFlagIntegerIndexed TypedArray element get/set/has/in/keys/delete dispatch.
// expect-exit: 0
// expect-stdout: getset 10 255 20 undefined undefined undefined
// expect-stdout: float16 1.5 -0.25
// expect-stdout: bigint64 -9007199254740993 42
// expect-stdout: props true false false false 0,1,2,extra
var u8 = new Uint8Array(3);
u8[0] = 10;
u8[1] = 255;
u8["2"] = 20;
u8[5] = 99;
u8[-1] = 77;
u8["-0"] = 88;
print("getset", u8[0], u8[1], u8[2], u8[5], u8[-1], u8["-0"]);

var f16 = new Float16Array(2);
f16[0] = 1.5;
f16[1] = -0.25;
print("float16", f16[0], f16[1]);

var b64 = new BigInt64Array(2);
b64[0] = BigInt("-9007199254740993");
b64[1] = BigInt(42);
print("bigint64", String(b64[0]), String(b64[1]));

u8.extra = 1;
print("props", 0 in u8, 5 in u8, "-0" in u8, delete u8[0], Object.keys(u8).join(","));
