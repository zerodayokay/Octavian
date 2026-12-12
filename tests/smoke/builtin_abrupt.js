// Why: iterable conversion and property access run user code.
// What: preserve abrupt completions and the spec's observable operation order.
// How: throw unique objects, perform moving collections and override an array iterator.
// expect-args: --nursery=8
// expect-exit: 0
// expect-stdout: built-in order ok
function check(v, message) { if (!v) throw new Error(message); }
const reason = {};
function throwsReason(action) {
    try { action(); } catch (e) { check(e === reason, "exception identity"); return; }
    throw new Error("missing exception");
}
const input = [99];
let order = "";
input[Symbol.iterator] = function* () {
    order += "i";
    yield { first: 1 };
    $262.gc();
    yield { second: 2 };
};
const err = new AggregateError(input, { toString() { order += "m"; return "fail"; } },
    { get cause() { order += "c"; return reason; } });
check(order === "mci" && err.cause === reason, "aggregate order");
check(err.errors[0].first === 1 && err.errors[1].second === 2 && err.errors.length === 2, "custom iterator");
check(new AggregateError("a😀").errors.length === 2, "code points");
throwsReason(() => new AggregateError({ get [Symbol.iterator]() { $262.gc(); throw reason; } }));
throwsReason(() => String.raw({ raw: { get length() { throw reason; } } }));
const ctor = new Proxy(function () {}, {
    get(_, key) { if (key === "prototype") throw reason; return undefined; }
});
throwsReason(() => Reflect.construct(ArrayBuffer, [Number.MAX_SAFE_INTEGER], ctor));
let rejected = false;
try { Reflect.construct(ArrayBuffer, [2, { maxByteLength: 1 }], ctor); }
catch (e) { rejected = e instanceof RangeError; }
check(rejected, "length constraint");
for (const name of ["toSpliced", "toReversed", "toSorted"]) {
    check(Array.prototype[Symbol.unscopables][name] === true, "unscopables");
}
print("built-in order ok");
