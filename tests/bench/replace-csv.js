// Why: CSV exports often expand a fixed delimiter across many short fields.
// What: 192 replaceAll operations on 2,048 rows. Expected checksum 12232896.
// How: Widen each comma to three bytes and observe a separator and a boundary character.

const source = "order,sku,quantity,price\n".repeat(2048);
let total = 0;
for (let pass = 0; pass < 192; ++pass) {
    const line = source.replaceAll(",", " | ");
    total += line.length + line.charCodeAt(6) + line.charCodeAt(line.length - 2);
}
print(total);
