// Why: An async yield waits a turn even if it already has its value.
// What: Check the request queue through next, throw, return and finally.
// How: Collect between turns and reenter next while resolving a result.
// expect-args: --nursery=8
// expect-exit: 0
// expect-stdout: yield queue ok
function check(ok, label) {
    if (!ok) throw new Error(label);
}
async function test() {
    const a = {}, b = {}, c = {}, d = {};
    const seen = [];
    async function* inner() {
        try {
            const sent = yield a;
            seen.push(sent === b);
            yield sent;
        } catch (e) {
            seen.push(e === c);
            yield e;
        } finally {
            $262.gc();
            yield 4;
        }
    }
    async function* outer() { return yield* inner(); }
    for (const make of [inner, outer]) {
        const g = make();
        const p = [g.next(), g.next(b), g.throw(c), g.return(d), g.next()];
        check(!seen.length, "synchronous execution");
        $262.gc();
        for (const [i, want] of [a, b, c, 4, d].entries()) {
            const r = await p[i];
            check(r.value === want && r.done === (i === 4), "step " + i);
        }
        check(seen.join() === "true,true", "sent and caught");
        seen.length = 0;
    }
    let begin;
    const gate = new Promise(resolve => { begin = resolve; });
    async function* echo() {
        let value = await gate;
        for (;;) value = yield value;
    }
    const busy = echo();
    const requests = [busy.next()];
    const values = [a];
    for (let i = 1; i < 64; ++i) {
        values.push({i});
        requests.push(busy.next(values[i]));
        if (i % 9 === 0) $262.gc();
    }
    const closed = busy.return(d);
    begin(a);
    for (let i = 0; i < values.length; ++i) {
        const r = await requests[i];
        check(!r.done && r.value === values[i], "queued argument " + i);
        if (i % 7 === 0) $262.gc();
    }
    check((await closed).value === d && (await busy.next()).done, "queued close");
    const g = inner();
    const first = g.next();
    let second;
    Object.defineProperty(Object.prototype, "then", {
        configurable: true,
        get() {
            delete Object.prototype.then;
            check(this.value === a && !this.done, "iterator result");
            $262.gc();
            second = g.next(b);
        }
    });
    check((await first).value === a, "first");
    check((await second).value === b, "reentered");
    check((await g.return(d)).value === 4 && (await g.next()).value === d, "return");
}
test().then(() => print("yield queue ok"), e => { throw e; });
