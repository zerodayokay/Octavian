// Why: String assembly, percent decoding and equality interact on small values.
// What: Round-trip a contiguous range of supplementary Unicode scalar values.
// How: Build independent four-octet escapes and UTF-16 pairs for comparison.
const hex = "0123456789ABCDEF";
function octet(byte) {
    return "%" + hex[byte >> 4] + hex[byte & 15];
}
function exercise() {
    const offset = 0x10000;
    const count = 65536;
    let total = 0;
    for (let i = 0; i < count; ++i) {
        const scalar = offset + i;
        const text = octet(0xf0 | (scalar >> 18)) + octet(0x80 | ((scalar >> 12) & 63)) +
            octet(0x80 | ((scalar >> 6) & 63)) + octet(0x80 | (scalar & 63));
        const expected = String.fromCharCode(0xd800 | (i >> 10), 0xdc00 | (i & 1023));
        if (decodeURIComponent(text) !== expected) throw new Error("scalar " + scalar);
        total += expected.length;
    }
    if (total !== count * 2) throw new Error("length");
    return total;
}
print(exercise());
