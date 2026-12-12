// Why: a reusable scratch map and set can outlive a single large input batch.
// What: process one large batch followed by small batches through the same two collections.
// How: check the size and lookup of every batch, then clear before accepting the next batch.
function batches() {
    const byId = new Map();
    const seen = new Set();
    let checksum = 0;
    for (let batch = 0; batch <= 512; batch++) {
        const count = batch === 0 ? 16384 : 4;
        for (let i = 0; i < count; i++) {
            byId.set(i, batch + i);
            seen.add(i);
        }
        if (byId.size !== count || seen.size !== count || !seen.has(count - 1)) {
            throw new Error("incorrect batch");
        }
        checksum += byId.get(count - 1);
        byId.clear();
        seen.clear();
    }
    if (byId.size !== 0 || seen.size !== 0) throw new Error("clear failed");
    return checksum;
}
print(batches());
