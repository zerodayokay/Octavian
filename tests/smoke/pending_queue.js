// Why: A pending await and outstanding next calls can coexist.
// What: Both roots survive queue growth, rejection and generator cleanup.
// How: Collect before releasing each gate, then check every response.
// expect-args: --nursery=8
// expect-exit: 0
// expect-stdout: pending queue ok
async function* reader(first, second) {
    const value = await first;
    const sent = yield value;
    try {
        await second;
    } catch (error) {
        yield [sent, error];
    }
}
async function exercise() {
    let release, fail;
    const first = new Promise(resolve => release = resolve);
    const second = new Promise((_, reject) => fail = reject);
    const generator = reader(first, second);
    const received = generator.next();
    const next = generator.next({ token: 42 });
    const pending = [];
    for (let i = 0; i < 32; ++i) pending.push(generator.next({ i }));
    $262.gc();
    const value = {};
    release(value);
    const initial = await received;
    if (initial.done || initial.value !== value) throw new Error("first await");
    $262.gc();
    const reason = {};
    fail(reason);
    const result = await next;
    if (result.done || result.value[0].token !== 42 || result.value[1] !== reason)
        throw new Error("queued argument or rejection lost");
    $262.gc();
    for (const response of pending) {
        const end = await response;
        if (!end.done || end.value !== undefined) throw new Error("request after completion");
    }
    print("pending queue ok");
}
exercise();
