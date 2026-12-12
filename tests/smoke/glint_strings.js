// Exercise the same lookup and call sites across prototype mutations,
// coercions, UTF-16 boundaries and a moving collection.
// expect-args: --nursery=8
// expect-exit: 0
// expect-stdout: string reads ok
function units(s) { return s?.length; }
function code(s, i) { return s.charCodeAt(i); }
function check(x, y) {
    if (!Object.is(x, y)) throw new Error("expected " + y + ", got " + x);
}
for (let n = 0; n < 512; ++n) {
    check(units("Octavian"), 8);
    check(code("Octavian", n & 1), n & 1 ? 99 : 79);
}
check(units(null), undefined);
check(units([1, 2, 3]), 3);
check(units({get length() {return 19;}}), 19);
check(units(new String("hi")), 2);
check(units("\uD83C\uDF0D"), 2);
check(code("\uD83C\uDF0D", 0), 0xD83C);
check(code("\uD83C\uDF0D", 1), 0xDF0D);
check(code("\uDC00", 0), 0xDC00);
check(code("abc", 3), NaN);
check(code("abc", -1), NaN);
check(code("", 0), NaN);
check(code("abc", 1.9), 98);
check(code(new String("abc"), "2"), 99);
let order = "";
const index = {valueOf() { order += "i"; return 2; }};
const obj = {charCodeAt: String.prototype.charCodeAt, toString() { order += "s"; return "xyz"; }};
check(code(obj, index), 122);
check(order, "si");

let rope = "xyz";
for (let i = 0; i < 80; ++i) rope += "1234";
const slice = rope.slice(2, -2);
$262.gc();
check(units(rope), 323);
check(units(slice), 319);
check(code(rope, 322), 52);
check(code(slice, 0), 122);
const repeated = "thin strings ".repeat(12);
for (let n = 0; n < 512; ++n) {
    check(code(repeated, n % 12 * 13), 116);
    check(code(repeated, 155), 32);
}
check(code(repeated, 156), NaN);

const descriptor = Object.getOwnPropertyDescriptor(String.prototype, "charCodeAt");
let seen = 0;
try {
    String.prototype.charCodeAt = function(i) { return 120 + i; };
    check(code("abc", 1), 121);
    Object.defineProperty(String.prototype, "charCodeAt", {
        configurable: true,
        get() { ++seen; return descriptor.value; }
    });
    check(code("abc", 1), 98);
    check(seen, 1);
} finally {
    Object.defineProperty(String.prototype, "charCodeAt", descriptor);
}
check(code("abc", 1), 98);
function compare(a, b, expected) {
    check(a === b, expected);
    check(a !== b, !expected);
}
for (let i = 0; i < 512; ++i) {
    const dynamic = String.fromCharCode(97 + (i & 1), 98);
    compare(dynamic, "ab", (i & 1) === 0);
    compare(dynamic, "aa", false);
    compare(dynamic, "abc", false);
    compare(dynamic, dynamic, true);
    compare("ab", "bb", false);
    compare("ab", new String("ab"), false);
    compare("ab", 12, false);
    compare("12", 12, false);
    compare("\uD83D\uDE03", String.fromCharCode(0xD83D, 0xDE03), true);
    compare("\uD83D", String.fromCharCode(0xDE03), false);
}
print("string reads ok");
