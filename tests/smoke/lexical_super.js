// Why: A constructor, its arrows and direct eval share a receiver binding.
// What: Observe the TDZ, initialization order, repeated super calls and home objects.
// How: Save closures across forced collections and exercise inline and spread calls.
// expect-args: --nursery=8
// expect-exit: 0
// expect-stdout: lexical super ok
function check(ok, label) {
    if (!ok) throw new Error(label);
}
function throws(kind, run, label) {
    try { run(); } catch (e) {
        check(e instanceof kind, label);
        return;
    }
    throw new Error(label + " did not throw");
}

let read, again;
let calls = 0;
let fields = 0;
class Base {
    constructor(x) {
        if (++calls === 1) throws(ReferenceError, read, "before binding");
        this.value = x;
    }
    get plus() { return this.value + 1; }
    method(v) { return this.plus + v; }
    static get tag() { return this.name; }
}
class Child extends Base {
    field = (++fields, read());
    captured = eval("() => super.plus");
    static brand = () => eval("super.tag");
    constructor(x) {
        read = () => eval("this");
        check(eval("1 + 2") === 3, "early eval");
        const create = () => () => super(...[x]);
        again = create();
        const out = again();
        check(out === this && this === read(), "shared receiver");
        check((() => eval("eval('new.target')"))() === Child, "nested new.target");
        check((() => super.method(3))() === x + 4, "super call receiver");
    }
}
const c = new Child(10);
$262.gc();
check(c.field === c && c.captured.call(null) === 11, "instance field");
check(Child.brand.call(null) === "Child", "static field");
throws(ReferenceError, again, "duplicate binding");
check(calls === 2 && fields === 1, "initialize exactly once");
class ViaEval extends Base {
    constructor() { eval("super(9)"); }
}
check(new ViaEval().value === 9, "direct eval super");
class Late extends Base {
    constructor() {
        try { return; } finally { super(20); }
    }
}
check(new Late().value === 20, "finally binding");
const obj = {
    __proto__: Base.prototype,
    probe() { return () => eval("super.plus"); }
};
const probe = obj.probe.call({value: 8});
$262.gc();
check(probe() === 9, "escaping method");
throws(SyntaxError, () => eval("new.target"), "script arrow");
throws(SyntaxError, () => {
    class Field { x = (() => eval("arguments"))(); }
    new Field();
}, "field arguments");
print("lexical super ok");
