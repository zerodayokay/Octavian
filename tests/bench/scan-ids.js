// Why: Look up exact 64-bit event ids without rounding them to Numbers.
// What: Query a batch containing ordinary and high-bit-set ids.
// How: Each iteration mixes absent, present and out-of-range probes.
const count = 16384;
const batch = new BigUint64Array(count);
const base = 1n << 63n;
for (let i = 0; i < count; ++i) batch[i] = base + BigInt(i);
let checksum = 0;
for (let i = 0; i < 16; ++i) {
    const pos = count - 1 - i;
    const found = batch.indexOf(base + BigInt(pos));
    const reversed = batch.lastIndexOf(base + BigInt(i));
    if (found !== pos || reversed !== i || batch.includes(base - 1n) || batch.includes(base + (1n << 64n)))
        throw new Error("bad id");
    checksum += found - reversed;
}
print(checksum);
