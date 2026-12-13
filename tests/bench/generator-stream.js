// Why: A long-lived generator yields repeatedly with the same frame shape.
// What: Emit a deterministic stream of records, receiving a stride through next().
// How: Verify the sum independently, including the number of yields and final value.
const count = 75000;
function* stream(n, step) {
    let offset = 0;
    for (let i = 0; i < n; ++i) {
        const stride = yield { index: i, offset };
        offset += stride === undefined ? step : stride;
    }
    return offset;
}
function run() {
    const it = stream(count, 3);
    let sum = 0;
    for (let i = 0; i < count; ++i) {
        const r = it.next(i % 2 === 0 ? 3 : undefined);
        if (r.done) throw new Error("early completion");
        sum += r.value.offset + r.value.index;
    }
    const end = it.next();
    if (!end.done || end.value !== count * 3) throw new Error("offset");
    return sum;
}
const sum = run();
if (sum !== 2 * count * (count - 1)) throw new Error("sum");
print(sum);
