// Why: A direct eval inherits private identities without exposing those names to other code.
// What: Read, write, test and shadow the same private spelling across classes and calls.
// How: Keep the eval closures alive across collection and check both parse and brand errors.
// expect-args: --nursery=8
// expect-exit: 0
// expect-stdout: private eval ok
function check(value, label) {
    if (!value) throw new Error(label);
}
function throws(kind, run) {
    try { run(); } catch (error) {
        check(error instanceof kind, "wrong error");
        return;
    }
    throw new Error("did not throw");
}
class Base {
    get prefix() { return "v"; }
}
class Counter extends Base {
    #count = 1;
    #add(step) { this.#count += step; }
    static #type = "counter";
    static kind = eval("this.#type");
    read = eval("() => this.#count");
    test(o) { return eval("#count in o"); }
    bump() { return () => eval("this.#add(2); super.prefix + this.#count"); }
    expose() { return eval("o => eval('o.#count')"); }
    inner() {
        return class {
            #count = 99;
            read() { return eval("this.#count + Counter.#type"); }
        };
    }
    indirect() { return (0, eval)("this.#count"); }
    missing() { return eval("this.#unknown"); }
}
class Other { #count = 7; }
const c = new Counter();
const add = c.bump();
const read = c.expose();
const Inner = c.inner();
$262.gc();
check(Counter.kind === "counter" && c.read() === 1, "initializer");
check(c.test(c) && !c.test(new Other()), "brand");
check(add() === "v3" && read(c) === 3, "private closure");
check(new Inner().read() === "99counter", "inner private shadows");
throws(TypeError, () => read(new Other()));
throws(SyntaxError, () => c.indirect());
throws(SyntaxError, () => c.missing());
function make() {
    let test, read;
    class Item {
        [(test = o => #id in o, read = o => o.#id, "number")] = 3;
        #id = 42;
        [#id in {} ? "bad" : "ok"]() { return this.#id; }
    }
    return [new Item(), test, read];
}
const [first, owns, get] = make();
const [second, nextOwns] = make();
$262.gc();
check(owns(first) && !owns(second) && !nextOwns(first), "fresh computed identity");
check(first.number === 3 && first.ok() === get(first), "computed closure");
throws(TypeError, () => { class A { #id; [first.#id] = 0; } });
class StampBase { constructor(o) { return o; } }
class Stamp extends StampBase {
    set #slot(v) { this.value = v; }
    get #slot() { return this.value; }
    static exercise(o) { o.#slot = 12; return o.#slot; }
}
const stamped = new Stamp({});
$262.gc();
throws(TypeError, () => new Stamp(stamped));
check(Stamp.exercise(stamped) === 12, "stamp survives duplicate");
print("private eval ok");
