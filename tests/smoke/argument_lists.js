// Why: apply reads a fixed length before any indexed access and arguments iterates live values.
// What: Exercise shifted packed, holey, accessor and proxy inputs and a large unmapped arguments object.
// How: Mutate later entries from getters, trigger collection, and check realm intrinsic identity.
// expect-args: --nursery=8
// expect-exit: 0
// expect-stdout: argument lists ok
const marker = {};
const original = Array.prototype.values;
function check(ok, label) {
    if (!ok) throw new Error(label);
}
function capture() {
    "use strict";
    return arguments;
}
const shifted = [0, 1, 2, 3, 4];
shifted.shift();
check(Array.from(capture.apply(null, shifted)).join() === "1,2,3,4", "shifted");
const holey = [1, , 3];
const inherited = Object.create(Array.prototype, {
    1: {get() { $262.gc(); this[2] = 9; return 5; }}
});
Object.setPrototypeOf(holey, inherited);
check(Array.from(capture.apply(null, holey)).join() === "1,5,9", "inherited getter");
const indexed = [1, 2];
Object.defineProperty(indexed, 0, {get() { this.length = 1; return 8; }});
const shortened = capture.apply(null, indexed);
check(shortened.length === 2 && shortened[0] === 8 && shortened[1] === undefined, "length snapshot");
const log = [];
const proxy = new Proxy([4, 5], {
    get(target, key) { log.push(key); return target[key]; }
});
capture.apply(null, proxy);
check(log.join() === "length,0,1", "proxy order");
let caught;
try { capture.apply(null, {get length() { throw marker; }}); } catch (e) { caught = e; }
check(caught === marker, "abrupt length");
const many = Array(6000).fill(marker);
Array.prototype.values = null;
const args = capture.apply(null, many);
Array.prototype.values = original;
$262.gc();
const iter = Object.getOwnPropertyDescriptor(args, Symbol.iterator);
check(iter.value === original && !iter.enumerable && iter.configurable && iter.writable, "iterator");
const d = Object.getOwnPropertyDescriptor(args, "callee");
const thrower = Object.getOwnPropertyDescriptor(Function.prototype, "caller").get;
check(d.get === thrower && d.set === thrower && !d.enumerable && !d.configurable, "restricted callee");
check(args.length === many.length && args[0] === marker && args[many.length - 1] === marker, "batch");
function mapped(a, b) {
    const it = arguments[Symbol.iterator]();
    check(it.next().value === a && arguments.callee === mapped, "mapped first");
    b = marker;
    $262.gc();
    check(it.next().value === marker && it.next().done, "aliased parameter");
}
mapped(1, 2);
function nested(arguments) {
    function inner(x) {
        const read = () => arguments;
        return [arguments.length, read()[0], eval("arguments[0]")];
    }
    return inner(marker);
}
const own = nested(null);
check(own[0] === 1 && own[1] === marker && own[2] === marker, "own arguments");
check((([x = 1], {y}, z, a = 1, b) => x).length === 3, "arrow length");
check((function* ({x = 1}, [y], ...z) {}).length === 2, "generator length");
check((async ({a} = {}, b) => b).length === 0, "default pattern length");
print("argument lists ok");
