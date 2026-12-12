// Why: repeated clear and refill should retain useful capacity for stable batches.
// What: process the same number of keys in small and large batches.
// How: checksum both collection sizes before each clear and verify the final state.
function refill(n, rounds) {
    const m = new Map();
    const s = new Set();
    let checksum = 0;
    for (let batch = 0; batch < rounds; batch++) {
        for (let i = 0; i < n; i++) {
            m.set(i, i);
            s.add(i);
        }
        checksum += m.size + s.size;
        m.clear();
        s.clear();
    }
    if (m.size || s.size || checksum !== n * rounds * 2) throw new Error("refill failed");
    return checksum;
}
print(refill(32, 4096));
print(refill(1024, 128));
