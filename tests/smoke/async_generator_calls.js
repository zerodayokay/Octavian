// Why: A method name alone cannot tell Ray which request to enqueue.
// What: Replace the callee at a single busy call site and borrow it on a bad receiver.
// How: Keep the generator blocked, collect across a proxy call, then drain in order.
// expect-args: --nursery=8
// expect-exit: 0
// expect-stdout: async generator calls ok
function check(ok, label) {
    if (!ok) throw new Error(label);
}
function issue(target, method, value) {
    target.send = method;
    return target.send(value, 123);
}
async function exercise() {
    let release;
    const gate = new Promise(resolve => { release = resolve; });
    async function* echo() {
        let value = await gate;
        for (;;) {
            try { value = yield value; }
            catch (error) { value = error.message; }
        }
    }
    const g = echo();
    const first = g.next();
    const queued = [];
    const inputs = [];
    for (let i = 0; i < 24; ++i) {
        inputs.push({i});
        queued.push(issue(g, g.next, inputs[i]));
    }
    // Adjacent calls must see the previous result in the next argument.
    const adjacent = [];
    adjacent.push(g.next("first"));
    adjacent.push(g.next("second"));
    check(adjacent[0] !== adjacent[1], "distinct promises");
    let traps = 0;
    const proxy = new Proxy(g.next, {
        apply(target, receiver, args) {
            ++traps;
            $262.gc();
            return Reflect.apply(target, receiver, args);
        }
    });
    const wrapped = issue(g, proxy, "proxy");
    const replacement = issue(g, function () { return this === g; }, 0);
    const caught = issue(g, g.throw, {message: "throw"});
    const finish = issue(g, g.return, "return");
    check(traps === 1 && replacement, "callee");
    const invalid = issue({}, g.next, 0);
    let rejected = false;
    try { await invalid; } catch (e) { rejected = e instanceof TypeError; }
    check(rejected, "invalid receiver");
    release("start");
    check((await first).value === "start", "first");
    for (let i = 0; i < queued.length; ++i) {
        const r = await queued[i];
        check(!r.done && r.value === inputs[i], "request " + i);
    }
    check((await adjacent[0]).value === "first", "first argument");
    check((await adjacent[1]).value === "second", "second argument");
    check((await wrapped).value === "proxy", "proxy");
    check((await caught).value === "throw", "throw");
    const result = await finish;
    check(result.done && result.value === "return", "return");
}
exercise().then(() => print("async generator calls ok"), e => { throw e; });
