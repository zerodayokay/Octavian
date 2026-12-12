// Why: Numeric JS arrays often cross a binary API boundary in batches.
// What: Pack signed and fractional readings into local typed array buffers.
// How: Test all three entry points, offsets, rounding and matching output.
const length = 8192;
const samples = [];
for (let i = 0; i < length; ++i) samples.push(((i * 61) & 65535) - 32768 + 0.75);
const staging = new Int16Array(length + 2);
let hash = 0;
for (let batch = 0; batch < 32; ++batch) {
    samples[batch] = batch * 101;
    const a = new Int16Array(samples);
    const b = Int16Array.from(samples);
    staging.set(samples, 1);
    for (let i = batch; i < length; i += 31) {
        const x = a[i];
        if (x !== b[i] || x !== staging[i + 1] || x !== Math.trunc(samples[i]))
            throw new Error("packing mismatch");
        hash = Math.imul(hash ^ x, 31);
    }
}
print(hash);
