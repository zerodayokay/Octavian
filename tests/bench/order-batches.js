// Why: Order processing combines several operations that are also measured in isolation.
// What: Parse batches, filter duplicate IDs, retain the most recent row, serialize and escape a report.
// How: Use distinct UTF-8 product names and checksum the resulting records and batch sizes.
const rows = [];
for (let i = 0; i < 512; ++i) {
    rows.push(JSON.stringify({
        id: i % 479, sku: i % 2 ? "coffee|large" : "ჩაი|small",
        price: (i % 100) + 0.75, qty: 1 + i % 7, unused: false
    }));
}

function processBatch(records, byId) {
    let duplicates = 0;
    for (const line of records) {
        const row = JSON.parse(line);
        if (byId.has(row.id)) duplicates++;
        byId.set(row.id, row);
    }
    if (duplicates !== 33 || byId.size !== 479) throw new Error("wrong order count");
    let sum = 0;
    for (const order of byId.values()) {
        const text = JSON.stringify({
            id: order.id,
            product: order.sku.replaceAll("|", " "),
            cents: Math.round(100 * order.price * order.qty)
        });
        sum = (Math.imul(31, sum) + text.length + text.charCodeAt(text.length - 2)) | 0;
    }
    byId.clear();
    return sum;
}

const orders = new Map();
let total = 0;
for (let batch = 0; batch < 128; ++batch) {
    total = (total + processBatch(rows, orders)) | 0;
}
print(total);
