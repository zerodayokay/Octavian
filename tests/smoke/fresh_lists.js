// Why: Packed stores can contain integers, doubles, object references or mixed values.
// What: Check exact lengths, odd-sized payloads, identity and growth after collection.
// How: Build argument lists and parsed arrays on both sides of the small-array limit.
// expect-args: --nursery=8
// expect-exit: 0
// expect-stdout: fresh lists ok
function assert(ok) { if (!ok) throw new Error("bad list"); }
let collect = false;
const p = new Proxy(function () {}, {
    get apply() {
        if (collect) $262.gc();
        return function (target, receiver, args) { return args; };
    },
    construct(target, args) { return args; }
});
function check(a, b) {
    assert(a !== b && Array.isArray(a) && Object.getPrototypeOf(a) === Array.prototype);
    assert(a.length === b.length);
    for (let j = 0; j < a.length; ++j) assert(Object.is(a[j], b[j]));
    a.push("more");
    assert(a.length === b.length + 1 && a.pop() === "more");
}
for (let i = 0; i < 200; ++i) {
    const o = {i};
    const refs = [o, {a:i}, {x:i}, o, o];
    const mix = [1, "a", null, undefined, -0, NaN, o, 3n, Symbol()];
    for (const row of [[1, 2, -3, i], [1, -0, 2.5, -7, 8], refs, mix.slice(0, 8), mix]) {
        check(p(...row), row);
        check(new p(...row), row);
    }
    const list = p(3, o, -0, "hi", 7n);
    const arr = JSON.parse('[[1,-2,3],[1,2.5,-0],[{"a":2},{"b":3}],["a",null,true],[0,1,2,3,4,5,6,7,8]]');
    if ((i & 31) === 0) $262.gc();
    check(list, [3, o, -0, "hi", 7n]);
    check(arr[0], [1,-2,3]);
    check(arr[1], [1,2.5,-0]);
    assert(arr[2][0].a === 2 && arr[2][1].b === 3);
    check(arr[3], ["a", null, true]);
    check(arr[4], [0,1,2,3,4,5,6,7,8]);
}
collect = true;
const o = {}, q = {};
check(p(o, q, o), [o, q, o]);
print("fresh lists ok");
