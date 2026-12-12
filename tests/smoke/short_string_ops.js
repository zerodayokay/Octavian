// Why: A flat payload can have padding. Equality must ignore it, and
// conversion must keep the sign of -0 and reject invalid digits.
// What: Exercise all small payload widths and mixed primitive inputs.
// How: Compare separately constructed strings, then change representation.
// expect-exit: 0
// expect-stdout: short strings ok
function check(ok) { if (!ok) throw new Error("short strings"); }
function compare(a, b) { return (a === b) === true && !(a !== b); }
function asNumber(a) { return +a; }
function increment(a) { return ++a; }
const inputs = ["", "a", "ab", "abc", "abcd", "abcde", "abcdef", "abcdefg", "abcdefgh", "abcdefghi",
                "a\u0000b", "π", "ß", "ნ", "ab🎭", "🎭🎭", "\udafe", "\udc21", "a\u0300"];
for (let i = 0; i < 12000; ++i) {
    const a = inputs[i % inputs.length];
    const b = ["", a, ""].join("");
    check(compare(a, b) && !compare(a, a + "x"));
    check(!a.length || !compare(a, a.slice(0, -1) + "!"));
    check(asNumber("0" + i) === i && increment(String(i)) === i + 1);
}
check(!compare("abc", "abd") && !compare("abcdefgh","abcdefgi"));
check(compare(0, -0) && !compare(NaN, NaN) && !compare(2, "2"));
check(!compare(null, undefined) && compare(2n, 2n));
check(asNumber("000000000") === 0 && asNumber("999999999") === 999999999);
check(asNumber("4294967296") === 4294967296 && Object.is(asNumber("-0"), -0));
check(asNumber("") === 0 && asNumber(" \t") === 0 && asNumber("1.5e2") === 150);
check(asNumber("0b101") === 5 && asNumber("0x21") === 33 && Number.isNaN(asNumber("12\0")));
check(asNumber({valueOf() { return "19"; }}) === 19 && increment(4n) === 5n);
print("short strings ok");
