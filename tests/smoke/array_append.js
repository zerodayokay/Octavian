// Why: Appending to a dense store must preserve the observable [[Set]] operation.
// What: Check capacity reuse, shifted starts, type changes and changing prototype descriptors.
// How: Warm one store site, then change the receiver or prototype without changing the site.
// expect-exit: 0
// expect-stdout: array append ok
function check(ok, label) {
    if (!ok) throw new Error(label);
}
function append(list, index, value) {
    "use strict";
    return list[index] = value;
}
function rejects(list, index, value) {
    try { append(list, index, value); } catch (e) { return e instanceof TypeError; }
    return false;
}
const inputs = [0, -0, NaN, 1.25, "z", {}, {k: 2}, undefined, null, 123n];
const data = [];
for (let i = 0; i < 12000; ++i) {
    check(append(data, i, i) === i && data.length === i + 1 && data[i] === i, "packed");
}
for (let i = 0; i < 50; ++i) data.shift();
data.length -= 300;
for (let i = 0; i < inputs.length; ++i) {
    const at = data.length;
    append(data, at, inputs[i]);
    check(Object.is(data[at], inputs[i]) && data.length === at + 1, "widen");
}
const sparse = [1, 2, 3, 4, 5];
delete sparse[1];
append(sparse, 5, 6);
check(!(1 in sparse) && sparse[5] === 6 && sparse.length === 6, "hole");
const proto = Object.create(Array.prototype);
const observed = [0, 1, 2];
Object.setPrototypeOf(observed, proto);
for (let i = 3; i < 1024; ++i) append(observed, i, i);
let calls = 0;
const at = observed.length;
Object.defineProperty(proto, at, {configurable: true, set(v) {
    check(this === observed && v === 42, "setter");
    ++calls;
}});
append(observed, at, 42);
check(calls === 1 && observed.length === at && !Object.hasOwn(observed, at), "intercept");
Object.defineProperty(proto, at, {configurable: true, writable: false, value: 55});
check(rejects(observed, at, 42) && observed.length === at && observed[at] === 55, "inherited readonly");
delete proto[at];
append(observed, at, 42);
check(observed[at] === 42 && observed.length === at + 1, "restored");
const readonly = [1, 2, 3];
Object.defineProperty(readonly, "length", {writable: false});
check(rejects(readonly, 3, 4) && readonly.length === 3 && !(3 in readonly), "length");
for (const lock of [Object.preventExtensions, Object.seal, Object.freeze]) {
    const blocked = lock([1, 2, 3]);
    check(rejects(blocked, 3, 42) && !(3 in blocked), "integrity");
}
print("array append ok");
