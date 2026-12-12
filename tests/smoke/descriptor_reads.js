// Why: A descriptor can read inherited attributes and call user code.
// What: Exercise ordinary descriptors between getters and proxy traps.
// How: Change the parent mid-batch, force a collection, and check that
// conversion is finished before the first definition on the target.
// expect-exit: 0
// expect-stdout: descriptor reads ok
function check(ok) { if (!ok) throw new Error("descriptor reads"); }
const fields = {};
for (let i = 0; i < 128; i++) {
    fields["k" + i] = {value: {i}, enumerable: i & 1, writable: i & 2, configurable: i & 4};
}
const obj = Object.create(null, fields);
for (let i = 0; i < 128; i++) {
    const d = Object.getOwnPropertyDescriptor(obj, "k" + i);
    check(d.value.i === i && d.enumerable === !!(i & 1) && d.writable === !!(i & 2) && d.configurable === !!(i & 4));
}
const base = Object.create(null);
function field(n) { return {__proto__: base, value: {n}}; }
const events = [];
const target = new Proxy({}, {defineProperty(o, p, d) {
    events.push("define " + p);
    return Reflect.defineProperty(o, p, d);
}});
const changes = {
    a: field(1),
    b: field(2),
    get c() {
        if (typeof $262 !== "undefined" && $262.gc) $262.gc();
        Object.defineProperty(base, "writable", {get() { events.push("inherited"); return true; }});
        return {value: {n: 3}};
    },
    d: field(4)
};
Object.defineProperties(target, changes);
check(events.join() === "inherited,define a,define b,define c,define d");
check(target.a.n === 1 && target.d.n === 4);
check(!Object.getOwnPropertyDescriptor(target, "b").writable && Object.getOwnPropertyDescriptor(target, "d").writable);
const bag = new Proxy({x: {value: 1}}, {get() { return {value: 2}; }});
check(Object.defineProperties({}, bag).x === 2);
const untouched = {};
try {
    Object.defineProperties(untouched, {a: {value: ""}, b: {value: 3, get() {}}});
    check(false);
} catch (e) { check(e instanceof TypeError && !("a" in untouched)); }
const flags = Object.defineProperties({}, {x: {enumerable: "yes", writable: {}, configurable: 0n}});
const d = Object.getOwnPropertyDescriptor(flags, "x");
check(d.value === undefined && d.enumerable && d.writable && !d.configurable);
print("descriptor reads ok");
