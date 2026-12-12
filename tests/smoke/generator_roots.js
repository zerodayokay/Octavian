// Why: A retained iterator must not pin its completed invocation or dead temporaries.
// What: Saved frames keep live values and release a receiver, a closure and arguments.
// How: Collect in a new job after KeptObjects clears, then resume live frames under GC.
// expect-args: --nursery=8
// expect-exit: 0
// expect-stdout: generator roots ok
const dead = [];
let closed, suspended;
function check(ok, what) {
    if (!ok) throw new Error(what);
}
function mark(tag) {
    const object = {tag};
    dead.push(new WeakRef(object));
    return object;
}
function discard() {}
(function () {
    const captured = mark("closure");
    function* receiver() { yield this.tag; return captured.tag; }
    closed = receiver.call(mark("this"));
    check(closed.next().value === "this", "receiver");
    check(closed.next(mark("argument")).value === "closure", "capture");
    function* temp() {
        discard(1, 2, 3, 4, 5, 6, 7, 8, 9, mark("temporary"));
        yield 1;
        yield 2;
    }
    suspended = temp();
    check(suspended.next().value === 1, "first");
})();
function combine(a, b, c) { return a.id + b + c.id; }
function* stream(seed) {
    const extra = arguments[2];
    for (let i = 0; i < 24; ++i) {
        const result = combine({id: seed.id + i}, yield i, extra);
        yield result;
    }
    return extra;
}
const extra = {id: 4};
const it = stream({id: 3}, null, extra);
Promise.resolve().then(() => {
    $262.gc();
    for (let i = 0; i < 4; ++i) {}
    for (const weak of dead) check(weak.deref() === undefined, "dead reference");
    check(closed.next().done && suspended.next().value === 2, "resume");
    for (let i = 0; i < 24; ++i) {
        check(it.next().value === i, "loop index");
        $262.gc();
        check(it.next(2).value === 9 + i, "live arguments");
    }
    check(it.next().value === extra && it.next().done, "overflow argument");
    print("generator roots ok");
}).catch(e => print("failure", e));
