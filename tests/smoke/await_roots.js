// Why: A resumed async function can grow the queue that owns its arguments.
// What: Preserve object identity and rejection reasons during that growth.
// How: Enqueue a burst inside each continuation and collect before returning.
// expect-args: --nursery=8
// expect-exit: 0
// expect-stdout: await roots ok
let calls = 0;
async function check(input, fail) {
    const item = await input;
    for (let i = 0; i < 150; ++i) Promise.resolve(i).then(() => ++calls);
    $262.gc();
    if (item !== input) throw new Error("changed input");
    if (fail) throw item;
    return await item;
}
async function run() {
    const values = Array.from({length: 8}, (_, index) => ({index}));
    const jobs = values.map((value, index) => check(value, index % 2));
    const results = await Promise.allSettled(jobs);
    for (let i = 0; i < values.length; ++i) {
        const outcome = results[i];
        if (i % 2 ? outcome.reason !== values[i] : outcome.value !== values[i])
            throw new Error("lost continuation " + i);
    }
    if (calls !== 1200) throw new Error("dropped jobs");
    print("await roots ok");
}
run();
