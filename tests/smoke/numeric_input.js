// Why: Eliding a numeric array iterator must preserve any visible iteration and conversion.
// What: Exercise list snapshots, observable iterator methods, sparse input and array-like views.
// How: Contrast the constructor, from and set at the same call sites with a small nursery.
// expect-args: --nursery=8
// expect-exit: 0
// expect-stdout: numeric input ok
function check(ok, label) {
    if (!ok) throw new Error(label);
}
function convert(input) {
    return new Uint16Array(input).join(",");
}
function from(input) {
    return Uint16Array.from(input).join(",");
}
const samples = [128, -0, NaN, Infinity, -Infinity, 0.5, 1.5, 2.5, -9.75, 2 ** 32 + 7, 5e-324];
for (const T of [Int8Array, Uint8Array, Uint8ClampedArray, Int16Array, Uint16Array, Int32Array,
                Uint32Array, Float16Array, Float32Array, Float64Array]) {
    const direct = new T(samples);
    const copied = T.from(samples);
    const batch = new T(samples.length + 4).fill(11);
    batch.subarray(1, batch.length - 1).set(samples, 1);
    check(batch[0] === 11 && batch[1] === 11 && batch[batch.length - 2] === 11, T.name + " padding");
    for (let i = 0; i < samples.length; ++i) {
        const oracle = new T(1);
        oracle[0] = samples[i];
        check(Object.is(oracle[0], direct[i]) && Object.is(oracle[0], copied[i]) &&
              Object.is(oracle[0], batch[i + 2]), T.name + " at " + i);
    }
}
for (const run of [convert, from]) {
    const input = [99, 1, 2, 3];
    input.shift();
    check(run(input) === "1,2,3", "start offset");
    input[Symbol.iterator] = function* () { yield 12; yield 34; };
    check(run(input) === "12,34", "iterator replacement");
    delete input[Symbol.iterator];
    let reads = 0;
    Object.defineProperty(input, Symbol.iterator, { configurable: true, get() {
        ++reads;
        input[1] = 22;
        return Array.prototype.values;
    } });
    check(run(input) === "1,22,3" && reads === 1, "iterator lookup");
    delete input[Symbol.iterator];
    const proto = Object.getPrototypeOf(input.values());
    const old = Object.getOwnPropertyDescriptor(proto, "next");
    let escaped;
    let got;
    try {
        Object.defineProperty(proto, "next", { configurable: true, get() {
            escaped = this;
            input.push(4);
            return old.value;
        } });
        got = run(input);
    } finally { Object.defineProperty(proto, "next", old); }
    check(got === "1,22,3,4" && escaped.next().done, "next getter exposed iterator");
    try {
        proto.next = function () { return { done: true }; };
        got = run(input);
    } finally { Object.defineProperty(proto, "next", old); }
    check(got === "", "next override");
    const sparse = [2, , 4];
    Object.setPrototypeOf(sparse, { __proto__: Array.prototype, get 1() { sparse.push(6); return 3; } });
    check(run(sparse) === "2,3,4,6", "inherited getter and growth");
    const changing = [{ valueOf() { changing[1] = 77; return 5; } }, 6];
    check(run(changing) === "5,6", "snapshot before conversion");
    changing[1] = 6;
    const out = new Uint16Array(2);
    out.set(changing);
    check(out.join(",") === "5,77", "live read during set");
    let traps = "";
    const proxy = new Proxy([8, 9], { get(t, k, receiver) {
        traps += typeof k === "symbol" ? "I" : k;
        return Reflect.get(t, k, receiver);
    } });
    check(run(proxy) === "8,9" && traps === "Ilength0length1length", "proxy order");
}
const observed = [1, 2, 3];
function Custom(n) {
    observed[1] = 9;
    return new Uint16Array(n);
}
check(Uint16Array.from.call(Custom, observed).join(",") === "1,2,3", "constructor after snapshot");
check(Uint16Array.from(observed, x => { observed[1] = 4; return x; }).join(",") === "1,9,3", "mapper after snapshot");
const view = new Uint8Array([7, 8, 9]);
view[Symbol.iterator] = undefined;
let lengths = 0;
Object.defineProperty(view, "length", { get() { ++lengths; return 2; } });
check(from(view) === "7,8" && lengths === 1, "array-like length");
const detached = new Uint8Array(3);
detached[Symbol.iterator] = null;
detached.buffer.transfer();
check(from(detached) === "", "array-like detached view");
print("numeric input ok");
