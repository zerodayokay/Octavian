// Why: A small async queue stays attached after its last request drains.
// What: Both the saved frame and a reusable queue must survive a moving GC.
// How: Collect while suspended, after completion and after queue growth.
// expect-args: --nursery=8
// expect-exit: 0
// expect-stdout: queue lifetime ok
async function* values() {
    yield { id: 1 };
    return { id: 2 };
}
async function consume(count) {
    const g = values();
    const requests = [];
    for (let i = 0; i < count; ++i) requests.push(g.next());
    $262.gc();
    const first = await requests[0];
    if (first.done || first.value.id !== 1) throw new Error("first");
    $262.gc();
    const last = await (count > 1 ? requests[1] : g.next());
    if (!last.done || last.value.id !== 2) throw new Error("last");
    for (let i = 2; i < count; ++i) {
        const result = await requests[i];
        if (!result.done || result.value !== undefined) throw new Error("drain");
    }
    $262.gc();
    if (!(await g.next()).done) throw new Error("closed");
    const marker = {};
    const result = await g.return(marker);
    if (!result.done || result.value !== marker) throw new Error("return");
}
(async () => {
    for (const count of [1, 2, 4, 5, 17]) await consume(count);
    print("queue lifetime ok");
})();
