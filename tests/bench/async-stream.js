// Why: A reader can keep a small pipeline full while a producer yields records.
// What: Maintain a rolling window of pending async generator requests.
// How: Check ordering and completion for every response and sum the indexes.
const count = 30000;
const windowSize = 8;
async function* stream() {
    for (let i = 0; i < count; ++i) yield {index: i};
}
async function run() {
    const g = stream();
    const pending = [];
    for (let i = 0; i < windowSize; ++i) pending.push(g.next());
    let sum = 0;
    for (let i = 0; i < count; ++i) {
        const k = i % windowSize;
        const r = await pending[k];
        if (r.done || r.value.index !== i) throw new Error("order");
        sum += r.value.index;
        pending[k] = g.next();
    }
    for (const p of pending) {
        if (!(await p).done) throw new Error("completion");
    }
    if (sum !== count * (count - 1) / 2) throw new Error("sum");
    print(sum);
}
run();
