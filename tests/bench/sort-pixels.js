// Why: Percentile filters need a sorted copy of a grayscale plane.
// What: Preserve the input plane and checksum every byte of each result.
// How: Use an offset view with a repeatable mix of all 256 intensity levels.
const size = 131072;
const src = new Uint8Array(size + 2).subarray(1, size + 1);
for (let i = 0; i < size; ++i) src[i] = (i * 199 + (i >>> 8)) & 255;
let checksum = 0;
for (let t = 0; t < 3; ++t) {
    src[t] = 255;
    const out = src.toSorted();
    if (src[t] !== 255) throw new Error("changed original");
    let prev = 0;
    for (let i = 0; i < size; ++i) {
        const x = out[i];
        if (x < prev) throw new Error("out of order");
        checksum = Math.imul(checksum ^ x, 31);
        prev = x;
    }
}
print(checksum);
