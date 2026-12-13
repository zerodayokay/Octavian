// Why: Async adapters and disposal can run arbitrary script during iterator cleanup.
// What: Check error precedence, rejected values, missing throw and awaited disposal.
// How: Count calls, keep errors alive across GC and require the final continuation.
// expect-args: --nursery=8
// expect-exit: 0
// expect-stdout: async cleanup ok
function check(ok, label) {
    if (!ok) throw new Error(label);
}
async function exercise() {
    const error = {};
    const cleanup = {};
    let closed = 0;
    const source = {
        [Symbol.iterator]() { return this; },
        next() { return {value: Promise.reject(error), done: false}; },
        return() { ++closed; $262.gc(); throw cleanup; }
    };
    let reason;
    try { for await (const x of source) throw x; } catch (e) { reason = e; }
    check(reason === error && closed === 1, "rejection takes precedence");
    source.next = () => ({value: 42, done: false});
    async function* delegate() { yield* source; }
    const it = delegate();
    check((await it.next()).value === 42, "delegate next");
    try { await it.throw(error); } catch (e) { reason = e; }
    check(reason === cleanup && closed === 2, "failed close during missing throw");
    check((await it.next()).done, "exhausted after throw");

    const dispose = it[Symbol.asyncDispose];
    const holder = {
        return() {
            check(this === holder && arguments.length === 0, "receiver");
            return {then(resolve) { $262.gc(); ++closed; resolve(42); }};
        }
    };
    check(await dispose.call(holder) === undefined && closed === 3, "await thenable");
    check(await dispose.call({}) === undefined, "no return");
    const failure = dispose.call({get return() { throw error; }});
    check(failure instanceof Promise, "throw becomes rejection");
    try { await failure; } catch (e) { reason = e; }
    check(reason === error, "getter rejection");
}
exercise().then(() => print("async cleanup ok"), e => print("failure", e));
