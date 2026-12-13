// Why: An await continuation can switch between plain values and pending promises.
// What: Check FIFO ordering, accessor effects, rejection and generator resumption.
// How: Reuse one async frame across all cases, forcing collections between turns.
// expect-args: --nursery=8
// expect-exit: 0
// expect-stdout: await reuse ok
function check(ok, label) {
    if (!ok) throw new Error(label);
}
const timeline = [];
async function exercise() {
    const record = {answer: 42};
    const error = {};
    Promise.resolve().then(() => timeline.push("before"));
    check(await record === record, "record");
    timeline.push("after");
    check(timeline.join() === "before,after", "one job");
    let reads = 0;
    Object.defineProperty(Object.prototype, "then", {
        configurable: true,
        get() {
            ++reads;
            $262.gc();
            return resolve => resolve(this.answer);
        }
    });
    let answer;
    try { answer = await record; } finally { delete Object.prototype.then; }
    check(answer === 42 && reads === 1, "inherited then");
    check(await record === record, "deleted then");
    const p = Promise.resolve(7);
    Object.defineProperty(p, "constructor", {get() { throw error; }});
    let caught = false;
    try { await p; } catch (e) { caught = e === error; }
    check(caught, "constructor");
    for (let i = 0; i < 10; ++i) {
        let finish;
        const pending = new Promise((resolve, reject) => { finish = i % 2 ? reject : resolve; });
        pending.then(() => timeline.push("f"), () => timeline.push("r"));
        Promise.resolve().then(() => {
            pending.then(() => timeline.push("F"), () => timeline.push("R"));
            $262.gc();
            finish(i);
        });
        let result;
        try { result = await pending; }
        catch (e) { result = -e; }
        timeline.push("a");
        check(result === (i % 2 ? -i : i), "completion");
        check(await i === i, "primitive");
        check(timeline.slice(-3).join() === (i % 2 ? "r,a,R" : "f,a,F"), "FIFO");
    }
    const ready = Promise.resolve(record);
    for (let i = 0; i < 8; ++i) {
        Promise.resolve().then(() => timeline.push("before"));
        check(await ready === record, "fulfilled identity");
        timeline.push("resumed");
        check(timeline.slice(-2).join() === "before,resumed", "fulfilled order");
        check(await i === i, "plain after fulfilled");
    }
    const descriptor = Object.getOwnPropertyDescriptor(Promise.prototype, "constructor");
    let observed = 0;
    Object.defineProperty(Promise.prototype, "constructor", {
        configurable: true,
        get() {
            ++observed;
            $262.gc();
            throw error;
        }
    });
    try {
        await ready;
        throw new Error("missing constructor lookup");
    } catch (e) {
        check(e === error && observed === 1, "constructor replaced");
    } finally {
        Object.defineProperty(Promise.prototype, "constructor", descriptor);
    }
    check(await ready === record, "constructor restored");
    async function* source() {
        yield await Promise.resolve(record);
        try { yield await Promise.reject(error); }
        catch (e) { yield e; }
        return 3;
    }
    const g = source();
    const a = g.next(), b = g.next(), c = g.next(), d = g.next();
    check((await a).value === record && (await b).value === error, "yield");
    check((await c).value === 3 && (await d).done, "completion");
}
exercise().then(() => print("await reuse ok"), e => { throw e; });
