// Why: A warmed loop can leave optimized code after opening or stepping
// an iterator, or call a user handler with a live iteration record.
// What: Completion state, cached next, moving GC and close ordering.
// How: Inject a failure on one transition at a time, after both loop
// paths have run often enough for the optimizing tier.
// expect-args: --nursery=8
// expect-exit: 0
// expect-stdout: iterator exits ok
function check(ok, name) {
    if (!ok) throw new Error(name);
}
function fold(src, record) {
    let sum = 0;
    for (const item of src) {
        sum += record(item);
        if (item === 12) break;
    }
    return sum;
}
const bodyError = {};
const closeError = {};
const stepError = {};
let point, opened, calls, closed;
function visit(n) {
    if (point === 1 && n === 9) throw bodyError;
    return n;
}
function source(limit) {
    let i = 0;
    return {
        [Symbol.iterator]() { return this; },
        get next() {
            if (++opened !== 1) throw new Error("next read twice");
            if (point === 2) throw stepError;
            return function () {
                ++calls;
                if (i === 8) {
                    if (point === 3) throw stepError;
                    if (point === 4) return {get done() { throw stepError; }};
                    if (point === 5) return {get value() { throw stepError; }};
                    if (point === 6) return 3;
                    if (point === 7) {
                        Object.defineProperty(this, "next", { value: null });
                        $262.gc();
                    }
                }
                return i < limit ? { value: ++i, done: false } : { done: true };
            };
        },
        return() {
            ++closed;
            if (point > 0) $262.gc();
            if (point === 1 || point === 8) throw closeError;
            return {};
        }
    };
}
function trial(p, limit) {
    point = p;
    opened = calls = closed = 0;
    let result, error;
    try { result = fold(source(limit), visit); } catch (e) { error = e; }
    check(opened === 1, "open");
    if (p === 1) {
        check(error === bodyError && closed === 1 && calls === 9, "body");
    } else if (p >= 2 && p <= 6) {
        check(p === 6 ? error instanceof TypeError : error === stepError, "step error");
        check(closed === 0 && calls === (p === 2 ? 0 : 9), "failed step");
    } else if (p === 8) {
        check(error === closeError && closed === 1 && calls === 12, "break");
    } else {
        check(error === undefined && result === (limit < 12 ? 55 : 78), "normal");
        check(closed === (limit < 12 ? 0 : 1) && calls === (limit < 12 ? 11 : 12), "count");
    }
}
for (let k = 0; k < 128; ++k) trial(0, k % 2 ? 10 : 16);
for (let p = 1; p <= 8; ++p) trial(p, 16);
trial(7, 10);

// Explicit and implicit steps share one cursor, even if the backing
// table changes before the next unit of work.
function drain(iterator, table, mutate) {
    let sum = 0, seen = 0;
    for (const value of iterator) {
        ++seen;
        sum += value;
        if (mutate && seen === 3) {
            check(iterator.next().value === 4, "external step");
            table.delete(5);
            for (let n = 65; n < 192; ++n) table.set(n, n);
            $262.gc();
        }
        if (mutate && seen === 5) {
            table.clear();
            table.set(9, 17);
        }
        if (seen > 256) throw new Error("stuck cursor");
    }
    return sum;
}
const map = new Map();
for (let i = 1; i <= 64; ++i) map.set(i, i);
for (let i = 0; i < 192; ++i) {
    const iter = i % 2 ? map.keys() : map.values();
    check(drain(iter, map, false) === 2080, "warm cursor");
}
const live = map.values();
check(drain(live, map, true) === 36, "live cursor");
map.set(10, 18);
check(live.next().done, "exhaustion");
// The backing store may move, change kind or shift while a cursor is
// live. A prototype getter at a hole must see an already advanced index.
function scan(items, mutate) {
    let sum = 0;
    const iterator = items.values();
    for (const item of iterator) {
        sum += typeof item === "object" ? item.n : item;
        if (mutate && item === 1) {
            items.shift();
            check(iterator.next().value === 3, "advanced index");
            items.push(9);
            const proto = Object.create(Array.prototype);
            Object.defineProperty(proto, "3", { get() {
                check(iterator.next().value === 6, "reentrant index");
                $262.gc();
                return 50;
            }});
            Object.setPrototypeOf(items, proto);
            delete items[3];
        }
    }
    return sum;
}
const ints = [], refs = [], doubles = [];
for (let i = 0; i < 64; ++i) {
    ints.push(i);
    refs.push({ n: i });
    doubles.push(i + 0.25);
}
for (let i = 0; i < 64; ++i) {
    check(scan(ints, false) === 2016, "packed int");
    check(scan(refs, false) === 2016, "packed reference");
    check(scan(doubles, false) === 2032, "packed double");
}
check(scan([1, 2, 3, 4, 5, 6, 7, 8], true) === 79, "array mutation");
// Each element layout has its own missing-value representation.
function fillHole(items, expected) {
    let reads = 0;
    const proto = Object.create(Array.prototype);
    Object.defineProperty(proto, "4", { get() { ++reads; return 100; } });
    Object.setPrototypeOf(items, proto);
    delete items[4];
    check(scan(items, false) === expected && reads === 1, "inherited element");
}
fillHole(ints, 2112);
fillHole(refs, 2112);
fillHole(doubles, 2127.75);
fillHole([0, 1, { n: 2 }, 3.5, 4, 5], 111.5);
print("iterator exits ok");
