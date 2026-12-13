// Why: Waiting tasks can outlive the realm layout in which they were queued.
// What: Preserve identity, order and error realms through a moving collection.
// How: Settle a pending await, add a realm before draining, then resume
// a generator through throw and return across its finally block.
// expect-args: --nursery=8
// expect-exit: 0
// expect-stdout: await handoff ok
function check(ok, label) {
    if (!ok) throw new Error(label);
}
const timeline = [];
const marker = {};
let fulfill;
const pending = new Promise(resolve => { fulfill = resolve; });
async function read(name, input) {
    const result = await input;
    check(result === marker, name + " value");
    timeline.push(name);
    return new TypeError(name);
}
const plain = read("plain", marker);
const one = read("pending", pending);
Promise.resolve().then(() => timeline.push("then"));
fulfill(marker);
const stream = (async function* () {
    try {
        yield marker;
    } catch (err) {
        yield err;
    } finally {
        await 1;
        yield 3;
    }
})();
const first = stream.next();
const other = $262.createRealm().global;
$262.gc();
async function exercise() {
    const [a, b] = await Promise.all([plain, one]);
    for (const e of [a, b]) check(e instanceof TypeError && !(e instanceof other.TypeError), "realm");
    check(timeline.join() === "plain,then,pending", "FIFO");
    const item = await first;
    check(item.value === marker && !item.done, "first");
    const err = new other.Error("foreign");
    const thrown = stream.throw(err);
    const closing = stream.return(4);
    const end = stream.next();
    $262.gc();
    const caught = await thrown;
    check(!caught.done && caught.value === err, "throw");
    const cleanup = await closing;
    check(!cleanup.done && cleanup.value === 3, "finally");
    const result = await end;
    check(result.done && result.value === 4, "return");
    print("await handoff ok");
}
exercise().catch(e => print("failure", e));
