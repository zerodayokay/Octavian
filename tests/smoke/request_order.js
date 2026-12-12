// Why: A yield must settle exactly one request before resuming the next.
// What: A single await, multiple reactions and a queued throw all keep FIFO order.
// How: Collect and subscribe between consecutive yields of a busy generator.
// expect-args: --nursery=8
// expect-exit: 0
// expect-stdout: request order ok
async function* source() {
    const a = yield 1;
    const b = yield a;
    try {
        yield b;
    } catch (error) {
        yield error;
    }
    return 5;
}
async function run() {
    for (let round = 0; round < 50; ++round) {
        const it = source(), a = {}, b = {}, error = {};
        const first = it.next(), second = it.next(a), third = it.next(b);
        const fourth = it.throw(error), last = it.next();
        if ((await first).value !== 1) throw new Error("first");
        const events = [];
        second.then(r => events.push(r));
        second.then(r => events.push(r));
        const result = await second;
        if (result.value !== a || events.length !== 2 || events[0] !== result || events[1] !== result)
            throw new Error("reaction order or identity");
        const item = await third;
        if (item.done || item.value !== b) throw new Error("third");
        if (round % 10 === 0) $262.gc();
        if ((await fourth).value !== error) throw new Error("throw");
        const end = await last;
        if (!end.done || end.value !== 5) throw new Error("return");
    }
    print("request order ok");
}
run();
