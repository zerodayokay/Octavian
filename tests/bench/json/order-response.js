// Why: Exercise compact HTTP responses as produced by an order handler.
// What: Serialize 500,000 records with changing integer IDs and nested data.
// How: Print a deterministic checksum of response lengths and ID digits.
function respond(count) {
    const order = { id: 0, state: "accepted", totalCents: 1395,
                    items: [{ sku: "cafe", qty: 3 }], paid: true };
    let sum = 0;
    for (let i = 0; i < count; i++) {
        order.id = i;
        const json = JSON.stringify(order);
        sum += json.length + json.charCodeAt(6);
    }
    return sum;
}
print(respond(500000));
