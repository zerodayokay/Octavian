// Why: Exercise decimal fields and millisecond timestamps in incoming order batches.
// What: Parse 1000 batches of 1024 six-field records.
// How: Accumulate a checksum of representative row values, lengths and totals.
function parseOrders(count) {
    const row = '{"ts":1796963805631,"price":13.95,"tax":0.19,"delta":-0.24,"qty":3,"total":41.85}';
    const batch = "[" + (row + ",").repeat(1023) + row + "]";
    let sum = 0;
    for (let i = 0; i < count; i++) {
        const rows = JSON.parse(batch);
        const v = rows[i % rows.length];
        sum += rows.length + v.ts % 1000 + v.qty
            + Math.round(100 * (v.price + v.tax + v.delta + v.total));
    }
    return sum;
}
print(parseOrders(1000));
