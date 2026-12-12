// Why: A filling or cloning loop must preserve coercion order, array holes and references.
// What: Check packed, shifted, sparse, widened, intercepted and non-writable arrays.
// How: Vary the inputs at the same call sites and force GC between batches.
// expect-args: --nursery=8
// expect-exit: 0
// expect-stdout: array batches ok
function check(x, why) {
    if (!x) throw new Error(why);
}
function clone(a) { return Array.from(a); }
function fill(a, value, start, end) { return a.fill(value, start, end); }
for (const n of [0, 1, 7, 26, 4095, 4096, 4097, 16385]) {
    const a = new Array(n);
    const ref = { n };
    for (const x of [1, -0, 1.5, NaN, ref, "string", 12n, null, undefined]) {
        check(fill(a, x) === a, "return receiver");
        const b = clone(a);
        check(a.length === n && b.length === n && b !== a, "count");
        for (let i = 0; i < n; i += 31) {
            check(Object.hasOwn(a, i) && Object.is(a[i], x) && Object.is(b[i], x), "copy");
        }
        if (n) b[0] = 555;
        check(!n || Object.is(a[0], x), "alias");
    }
    const old = new Array(n).fill(ref);
    const young = clone(old);
    if (typeof gc === "function") gc();
    if (n) check(young[n - 1] === ref, "reference after collection");
}
const shifted = [1, 2, 3, 4];
shifted.shift();
shifted.length = 8;
fill(shifted, 5.5, 2, 7);
check(shifted.join() === "2,3,5.5,5.5,5.5,5.5,5.5," && !(7 in shifted), "grow shifted");
const expanded = clone(shifted);
check(Object.hasOwn(expanded, 7) && expanded[7] === undefined, "create missing");
shifted.push(5);
delete shifted[1];
fill(shifted, {}, 1, 2);
check(typeof shifted[1] === "object" && shifted[8] === 5 && !(7 in shifted), "partial widen");
const coerced = [1,2,3];
fill(coerced, 4, 1, {valueOf() { coerced.length = 0; return 3; }});
check(!(0 in coerced) && coerced.join() === ",4,4", "end shortened");
let writes = 0;
const shadowed = new Array(3);
fill(shadowed, 4, {valueOf() {
    Object.setPrototypeOf(shadowed, {__proto__: Array.prototype, set 1(v) { writes += v; }});
    return 0;
}});
check(writes === 4 && !Object.hasOwn(shadowed, 1) && shadowed[2] === 4, "inherited setter");
const frozen = [1,2];
let threw = false;
try { fill(frozen, 9, {valueOf() { Object.freeze(frozen); return 0; }}); }
catch (e) { threw = e instanceof TypeError; }
check(threw && frozen[0] === 1, "frozen");
const src = [1, 2, 3];
const mapped = Array.from(src, x => { src[1] = 5; return x; });
check(mapped.join() === "1,5,3", "live iterator");
function Sink() {
    return new Proxy({}, { defineProperty(t, k, d) {
        if (k === "0") src[1] = 11;
        return Reflect.defineProperty(t, k, d);
    } });
}
check(Array.from.call(Sink, src)[1] === 11, "custom receiver");
src[Symbol.iterator] = function* () { yield 9; };
check(clone(src).join() === "9", "custom iterator");
const accessor = [4, 6];
Object.defineProperty(accessor, 0, { get() { accessor[1] = 8; return 7; } });
check(clone(accessor).join() === "7,8", "custom getter");
print("array batches ok");
