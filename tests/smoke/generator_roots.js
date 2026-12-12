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
    // The two invocations suspend at the same PC but have different
    // overflow argument spans. Each replacement must survive compaction.
    function* repeat(first) {
        let current = first, last = first;
        for (;;) {
            const sent = yield [current, arguments.length, arguments[2], this, last];
            if (sent === null) return current;
            last = current;
            current = sent;
        }
    }
    const receiver = {};
    const pair = [repeat.call(receiver, extra), repeat.call(receiver, extra, 2, receiver)];
    let previous = [extra, extra];
    for (let i = 0; i < 32; ++i) {
        for (let j = 0; j < pair.length; ++j) {
            const next = {i, j};
            const r = pair[j].next(next);
            check(r.value[0] === (i === 0 ? previous[j] : next), "same PC");
            check(r.value[1] === (j ? 3 : 1) && r.value[2] === (j ? receiver : undefined), "arity");
            check(r.value[4] === previous[j], "live local");
            check(r.value[3] === receiver, "this");
            if (i !== 0) previous[j] = next;
            $262.gc();
        }
    }
    check(pair[0].next(null).value === previous[0] && pair[1].next(null).value === previous[1], "final send");
    print("generator roots ok");
}).catch(e => print("failure", e));
