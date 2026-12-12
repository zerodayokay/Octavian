// Four shapes at one read site. Change a quantity on every call.
const rows = [
    {price: 125, qty: 3}, {qty: 4, price: 150}, {id: 1, qty: 2, price: 200},
    {price: 100, sku: "tea", qty: 1}
];

function warmKernel(iteration) {
    const quantity = 1 + (iteration & 15);
    rows[0].qty = quantity;
    let cents = 0;
    for (let i = 0; i < 65536; ++i) {
        const row = rows[i & 3];
        cents += row.qty * row.price;
    }
    if (cents !== (quantity * 125 + 1100) * 16384) throw new Error("cost");
    return cents;
}
