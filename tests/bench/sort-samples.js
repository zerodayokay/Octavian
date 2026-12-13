// Why: Telemetry batches contain noisy signed values, missing samples and ties.
// What: Sort Float64 input in place and verify order, missing counts and a rolling hash.
// How: Use reproducible pseudo-random values with regularly spaced NaNs.
const n = 65536;
const readings = new Float64Array(n);
let state = 42;
let hash = 0;
for (let t = 0; t < 3; ++t) {
    let missing = 0;
    for (let i = 0; i < n; ++i) {
        state = (Math.imul(state, 1664525) + 1013904223) | 0;
        if ((i & 511) === 0) {
            readings[i] = NaN;
            ++missing;
        } else readings[i] = state / 1024;
    }
    readings.sort();
    for (let i = 0; i < n; ++i) {
        const x = readings[i];
        if (Number.isNaN(x) !== (i >= n - missing) || (i && x < readings[i - 1]))
            throw new Error("out of order");
        hash = Math.imul(hash ^ (x * 1024), 31);
    }
}
print(hash);
