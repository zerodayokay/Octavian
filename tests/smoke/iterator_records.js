// Why: IteratorStepValue may consume an intrinsic result before it escapes.
// What: Live cursors, captured next methods, resizes, prototype lookups and abrupt close.
// How: Interleave explicit and implicit steps and mutate the receiver between steps.
// expect-exit: 0
// expect-stdout: iterator records ok
function check(ok, message) {
    if (!ok) throw new Error(message);
}

const prices = new Map([[0, 2], [1, 4], [2, 6]]);
const cursor = prices.values();
const visited = [];
for (const x of cursor) {
    visited.push(x);
    if (x === 2) {
        prices.delete(1);
        prices.set(2, 7);
        for (let k = 3; k < 160; ++k) prices.set(k, k);
    }
    if (x === 7) {
        check(cursor.next().value === 3, "explicit next");
        prices.clear();
        prices.set(0, 11);
    }
}
prices.set(2, 8);
check(visited.join() === "2,7,11" && cursor.next().done, "Map cursor after clear");
const a = cursor.next();
check(a.done && a.value === undefined && a !== cursor.next(), "fresh result");
const set = new Set([1, 2, 3]);
const setIter = set.values();
let seen = "";
for (const value of setIter) {
    seen += value;
    if (value === 1) { set.delete(2); set.add(4); }
}
set.add(5);
check(seen === "134" && setIter.next().done, "Set cursor");
const empty = new Map();
const late = empty.keys();
empty.set(undefined, 1);
check(Array.from(late).length === 1 && late.next().done, "undefined key");
const entries = [...prices];
check(entries[0] !== entries[1] && entries[1].join() === "2,8", "entry identity");

const arr = [1, 2, 3];
const values = arr.values();
const out = [];
for (const x of values) {
    out.push(x);
    if (x === 1) {
        delete arr[1];
        const proto = Object.create(Array.prototype);
        Object.defineProperty(proto, 1, {get() { return 10 + values.next().value; }});
        Object.setPrototypeOf(arr, proto);
        arr.push(4);
    }
    if (x === 4) arr.length = 0;
}
check(out.join() === "1,13,4" && values.next().done, "reentrant getter");
const buffer = new ArrayBuffer(8, { maxByteLength: 16 });
const view = new Float32Array(buffer);
view[0] = -0;
view[1] = 42;
const observed = [];
for (const v of view) {
    observed.push(v);
    if (observed.length === 1) { buffer.resize(16); view[2] = 9; }
    if (observed.length === 3) buffer.resize(4);
}
check(Object.is(observed[0], -0) && observed.join() === "0,42,9", "live typed length");

for (const iter of [prices.keys(), set.values(), [1,2,3].values()]) {
    let reads = 0, closed = 0;
    const native = iter.next;
    Object.defineProperty(iter, "next", {
        get() { ++reads; return native; }, configurable: true
    });
    let count = 0;
    for (const value of iter) {
        if (++count === 1) {
            iter.return = function () { ++closed; return {}; };
            Object.defineProperty(iter, "next", { value() { throw new Error("late read"); } });
        } else break;
    }
    check(reads === 1 && count === 2 && closed === 1, "next captured, return live");
}
const custom = prices.values();
let calls = 0;
custom.next = () => ({get done() { return ++calls === 2; }, value: 41});
check([...custom].join() === "41" && calls === 2, "overridden next");
const wrong = new Set([1]).values();
wrong.next = prices.keys().next;
let threw = false;
try { [...wrong]; } catch (e) { threw = e instanceof TypeError; }
check(threw, "borrowed incompatible native");
// Warm one opening site, then change data properties without changing
// their attributes. A new loop must see both the current symbol method
// and the current next, while a loop already in progress keeps its next.
function collect(it) {
    let code = 0;
    for (const x of it) code = code * 10 + x;
    return code;
}
const stream = new Map([[1, 2], [3, 4]]);
for (let i = 0; i < 4096; ++i) check(collect(stream.values()) === 24, "warm open");
const mapIter = Object.getPrototypeOf(stream.values());
const shared = Object.getPrototypeOf(mapIter);
const oldSelf = shared[Symbol.iterator];
const oldNext = mapIter.next;
let symbolCalls = 0, nextCalls = 0;
shared[Symbol.iterator] = function () {
    ++symbolCalls;
    return [9].values();
};
check(collect(stream.values()) === 9 && symbolCalls === 1, "replaced iterator symbol");
shared[Symbol.iterator] = oldSelf;
mapIter.next = function () {
    mapIter.next = oldNext;
    ++nextCalls;
    return oldNext.call(this);
};
check(collect(stream.values()) === 24 && nextCalls === 3, "captured prototype method");
let lookups = "";
Object.defineProperty(mapIter, Symbol.iterator, {
    configurable: true,
    get() {
        lookups += "i";
        return function () { lookups += "s"; return this; };
    }
});
Object.defineProperty(mapIter, "next", {
    configurable: true,
    get() { lookups += "n"; return oldNext; }
});
check(collect(stream.values()) === 24 && lookups === "isn", "open getter order");
delete mapIter[Symbol.iterator];
Object.defineProperty(mapIter, "next", {value: oldNext, writable: true, configurable: true});
print("iterator records ok");
