// Exhaustion jumps past the body. Re-check membership after a deletion,
// preserve outer cursors across nested calls and unwind a throwing proxy.
// expect-args: --nursery=8
// expect-exit: 0
// expect-stdout: for-in branches ok
function enumerate(o, mutate) {
    let result = "";
    for (const key in o) {
        if (mutate && key === "a") {
            delete o.b;
            o.extra = 9;
        }
        result += key;
    }
    return result;
}
for (let i = 0; i < 500; i++) {
    const o = {a: 1, b: 2, c: 3};
    if (enumerate(o, false) !== "abc") throw new Error("packed state");
}
if (enumerate({}, false) !== "" || enumerate(null, false) !== "") throw new Error("empty state");
if (enumerate({a: 1, b: 2, c: 3}, true) !== "ac") throw new Error("removed key");
const child = Object.create({inherited: true});
child.x = 1;
if (enumerate(child, false) !== "xinherited") throw new Error("inherited keys");
if (enumerate([1,,3], false) !== "02") throw new Error("sparse keys");
function nested(o, collect) {
    let total = 0;
    for (const key in o) {
        if (key === "b") continue;
        if (collect && key === "c") $262.gc();
        for (const inner in o) {
            if (inner === "c") break;
            total += o[key] + o[inner];
        }
    }
    return total;
}
for (let i = 0; i < 200; i++) {
    if (nested({a: 1, b: 2, c: 3}, i === 199) !== 14) throw new Error("nested state");
}
const marker = {};
const throwing = new Proxy({a: 1}, {ownKeys() { throw marker; }});
let caught = false;
try { enumerate(throwing, false); } catch (e) { caught = e === marker; }
if (!caught || enumerate({a: 1}, false) !== "a") throw new Error("abrupt completion");
print("for-in branches ok");
