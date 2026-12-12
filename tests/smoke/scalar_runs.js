// Why: The scalar fast path can skip user conversions only for an entire
// run of integer arguments. The fallback must join split surrogate pairs.
// What: Exercise both edges of the flat buffer and mix in a coercible value.
// How: Check the exact units, conversion order and index of the first error.
// expect-exit: 0
// expect-stdout: scalar runs ok
function check(ok, message) {
    if (!ok) throw new Error(message);
}
for (const count of [63, 64, 65, 1023, 8201]) {
    const set = [0, 127, 128, 2047, 2048, 65535, 65536, 0x10ffff];
    const codes = Array.from({length: count}, (_, i) => set[i % set.length]);
    const text = String.fromCodePoint.apply(null, codes);
    let offset = 0;
    for (const cp of codes) {
        check(text.codePointAt(offset) === cp, "scalar");
        offset += cp > 65535 ? 2 : 1;
    }
    check(offset === text.length, "length");
    codes[count - 2] = 0xd83d;
    codes[count - 1] = 0xde03;
    check(String.fromCodePoint(...codes).endsWith("😃"), "pair");
    let conversions = "";
    codes[1] = { valueOf() { conversions += "a"; return 0x10000; } };
    codes[count - 1] = { valueOf() { conversions += "b"; return 0; } };
    codes[count - 2] = 0x110000;
    let threw = false;
    try { String.fromCodePoint(...codes); }
    catch (e) { threw = e instanceof RangeError; }
    check(threw && conversions === "a", "range");
    codes[count - 2] = 0xdc00;
    conversions = "";
    const lone = String.fromCodePoint(...codes);
    check(conversions === "ab" && !lone.isWellFormed(), "surrogate");
}
print("scalar runs ok");
