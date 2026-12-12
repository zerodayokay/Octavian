// Why: Evaluating a getter or an assignment's right hand side can change
// the binding selected by with, including its visibility via @@unscopables.
// What: Dynamic references survive deletion, shadowing, suspension and GC.
// How: Compare observable side effects with the selected outer or inner base.
// expect-args: --nursery=8
// expect-exit: 0
// expect-stdout: dynamic references ok
function check(ok, label) {
    if (!ok) throw new Error(label);
}
function deleted() {
    let x = 12;
    const obj = { get x() { delete this.x; $262.gc(); return 4; } };
    with (obj) { x *= 3; }
    check(x === 12 && obj.x === 12, "compound");
    Object.defineProperty(obj, "x", { configurable: true, get() { delete obj.x; return 3; } });
    let old;
    with (obj) { old = x++; }
    check(old === 3 && obj.x === 4 && x === 12, "postfix");
    with (obj) { x &&= (delete obj.x, $262.gc(), 9); }
    check(obj.x === 9 && x === 12, "logical");
    with (obj) { x = (delete obj.x, 3); }
    check(obj.x === 3 && x === 12, "simple");
    const rhs = { get first() { delete obj.x; return undefined; } };
    with (obj) { ({first: x = 14} = rhs); }
    check(obj.x === 14 && x === 12, "destructure");
}
function added() {
    let x = 2;
    const obj = {};
    with (obj) { x += (obj.x = 4, 7); }
    check(x === 9 && obj.x === 4, "shadow");
    obj[Symbol.unscopables] = { x: true };
    with (obj) { x = (obj[Symbol.unscopables].x = false, 8); }
    check(x === 8 && obj.x === 4, "visibility");
}
function order() {
    const calls = [];
    const p = new Proxy({ x: 1 }, {
        has(o, k) { calls.push("has"); return k in o; },
        get(o, k) {
            calls.push(k === Symbol.unscopables ? "scope" : "get");
            $262.gc();
            return o[k];
        },
        set(o, k, v) { calls.push("set"); o[k] = v; return true; }
    });
    with (p) { x += 5; }
    check(calls.join() === "has,scope,has,get,has,set", "proxy " + calls);
    calls.length = 0;
    with (p) { x = 4; }
    check(calls.join() === "has,scope,has,set", "plain " + calls);
    const marker = {};
    let caught, changed = false;
    const throws = new Proxy({}, { has() { throw marker; } });
    try { with (throws) { x = (changed = true); } } catch (e) { caught = e; }
    check(caught === marker && !changed, "abrupt");
}
function* suspended(o) {
    let x = 17;
    with (o) { x += yield 1; }
    return x;
}
deleted();
added();
order();
const obj = { x: 2 };
const g = suspended(obj);
check(g.next().value === 1, "yield");
delete obj.x;
$262.gc();
check(g.next(5).value === 17 && obj.x === 7, "resume");
print("dynamic references ok");
