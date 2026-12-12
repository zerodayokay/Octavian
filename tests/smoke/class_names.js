// Why: Class names must be observable before static initialization and must
// not overwrite a method called "name" or create an extra lexical binding.
// What: Check destructuring, private methods, fields and computed keys.
// How: Observe the inferred name inside and outside a class, including after GC.
// expect-args: --nursery=8
// expect-exit: 0
// expect-stdout: class names ok
function check(ok, label) {
    if (!ok) throw new Error(label);
}
const [cls = (class { static initial = this.name; })] = [];
check(cls.name === "cls" && cls.initial === "cls", "binding");
let assigned;
({ y: assigned = class extends cls { constructor() { super(); } } } = {});
check(assigned.name === "assigned" && new assigned() instanceof cls, "assignment");
const desc = Object.getOwnPropertyDescriptor(assigned, "name");
check(desc.configurable && !desc.writable && !desc.enumerable, "name attributes");
const obj = {
    ordinary: class { static initial = this.name; },
    ["computed"]: (class { static initial = this.name; }),
    ["shadow"]: class { static name() { return this; } },
    explicit: class Declared {},
    ["fn"]: (function () {})
};
check(obj.ordinary.initial === "ordinary" && obj.computed.initial === "computed", "keys");
check(obj.shadow.name() === obj.shadow && obj.explicit.name === "Declared", "own names");
check(obj.fn.name === "fn", "function");
let variable = class { read() { return variable; } };
const instance = new variable();
variable = "outside";
check(instance.read() === "outside", "lexical name");
const s = Symbol("field");
let reads = 0;
const key = { [Symbol.toPrimitive]() { ++reads; return s; } };
class Box {
    #hidden = (class { static initial = this.name; });
    static #callback = () => 0;
    static #privateMethod() {}
    async *#values() {}
    public = function () {};
    static fn = function () {};
    0x10 = () => 0;
    [key] = class { static initial = this.name; };
    static [s] = class { static initial = this.name; };
    getNames() {
        return [this.#hidden.initial, Box.#callback.name, Box.#privateMethod.name, this.#values.name];
    }
}
$262.gc();
const first = new Box();
$262.gc();
const second = new Box();
check(first.getNames().join() === "#hidden,#callback,#privateMethod,#values", "private");
check(first.public.name === "public" && Box.fn.name === "fn" && first[16].name === "16", "public");
check(first[s].initial === "[field]" && second[s].initial === "[field]", "computed");
check(Box[s].initial === "[field]" && reads === 1, "coercion count");
check((class { constructor() {} }).name === "", "anonymous explicit constructor");
class Scope { modify() { Scope = null; } }
const captured = new Scope();
Scope = 1;
let failure;
try { captured.modify(); } catch (e) { failure = e; }
check(failure instanceof TypeError && Scope === 1, "immutable inner name");
let Shadowed = Object;
failure = undefined;
try { void (class Shadowed extends Shadowed {}); } catch (e) { failure = e; }
check(failure instanceof ReferenceError, "heritage TDZ");
let read;
const C = class Named extends (read = () => Named, Object) {};
check(read() === C, "heritage capture");
function rejects(fn) {
    let error;
    try { fn(); } catch (e) { error = e; }
    check(error instanceof TypeError, "non-configurable property");
}
const proto = { toString() { $262.gc(); return "prototype"; } };
rejects(() => class { static [proto]() {} });
rejects(() => class { static get [proto]() {} });
rejects(() => class { static set [proto](x) {} });
rejects(() => class { static [proto] = 0; });
let traps = 0;
class Base {
    constructor() {
        return new Proxy({}, { defineProperty() { ++traps; $262.gc(); return false; } });
    }
}
rejects(() => new (class extends Base { [s] = () => 1; })());
check(traps === 1, "single failed field definition");
const halves = { get [s]() { return this.x; }, set [s](v) { this.x = v; } };
halves[s] = 19;
check(halves[s] === 19, "accessor pair");
print("class names ok");
