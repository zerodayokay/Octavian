// Why: Missing then properties can appear on a receiver or its prototype.
// What: Warm both shape checks and watch the next settlement observe each change.
// How: Alternate records and iterator results, including a collecting getter.
// expect-args: --nursery=8
// expect-exit: 0
// expect-stdout: then lookup ok
function check(ok, label) {
    if (!ok) throw new Error(label);
}
async function* numbers() {
    for (let i = 0; ; ++i) yield i;
}
async function exercise() {
    const record = {id: 7};
    const g = numbers();
    for (let i = 0; i < 20; ++i) {
        check(await record === record, "record");
        check((await g.next()).value === i, "order");
    }
    let hits = 0;
    Object.defineProperty(Object.prototype, "then", {
        configurable: true,
        get() {
            ++hits;
            $262.gc();
            return resolve => resolve(this === record ? this.id : this.value);
        }
    });
    try {
        check(await g.next() === 20, "iterator result");
        check(await record === 7, "record prototype");
    } finally {
        delete Object.prototype.then;
    }
    check(hits === 2 && await record === record, "prototype deletion");
    const error = {};
    Object.defineProperty(record, "then", {
        configurable: true,
        get() { ++hits; throw error; }
    });
    let caught;
    try { await record; } catch (e) { caught = e; }
    check(caught === error && hits === 3, "own getter");
    delete record.then;
    check(await record === record, "own deletion");
    Object.setPrototypeOf(record, {then(resolve) { resolve(11); }});
    check(await Promise.resolve(record) === 11, "receiver prototype");
    check((await g.return()).done, "close");
}
exercise().then(() => print("then lookup ok"), e => { throw e; });
