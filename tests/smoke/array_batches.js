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
    $262.gc();
    if (n) check(young[n - 1] === ref, "reference after collection");
}
// Old stores and nursery cards. Overwrite the original roots so the
// wide copy owns the first and last live reference on each card.
function widenRefs(size) {
    const source = new Array(size).fill({id: -1});
    for (let i = 1; i < size; i += 32) source[i] = {id: i};
    const copy = clone(source);
    copy[0] = null;
    source.fill(null);
    return copy;
}
const many = widenRefs(8195);
$262.gc();
for (let i = 1; i < many.length; i += 32) {
    check(many[i].id === i && many[i + 1].id === -1, "remembered line");
}
// Fill partial cards with repeated references on both sides of a slot
// that must keep its own identity. A tagged store also includes holes.
function sharedRows(tagged) {
    const size = 4113;
    const first = { label: 0 };
    const last = { label: 1 };
    const rows = new Array(size).fill(first);
    if (tagged) rows[0] = "header";
    rows.fill(last, 29, size - 17);
    rows[2017] = { label: 2 };
    if (tagged) {
        delete rows[2018];
        rows[2019] = -0;
    }
    return rows;
}
const compressed = sharedRows(false);
const tagged = sharedRows(true);
$262.gc();
for (const rows of [compressed, tagged]) {
    const end = rows.length - 17;
    check(rows[1].label === 0 && rows[29].label === 1 && rows[2017].label === 2, "retained groups");
    for (let i = 1; i < rows.length; i++) {
        if (i === 2017) continue;
        if (rows === tagged && i === 2018) check(!(i in rows), "hole in group");
        else if (rows === tagged && i === 2019) check(Object.is(rows[i], -0), "number in group");
        else check(rows[i] === rows[i < 29 || i >= end ? 1 : 29], "reference after GC");
    }
}
check(tagged[0] === "header" && compressed[0] === compressed[1], "first slot");

const holes = new Array(261);
fill(holes, -17, 0, 259);
for (let i = 5; i < 259; i += 31) delete holes[i];
fill(holes, 123, 36, 213);
fill(holes, 0.25, 0, 1);
for (let i = 1; i < holes.length; ++i) {
    const covered = i >= 36 && i < 213;
    const absent = i >= 259 || !covered && (i - 5) % 31 === 0;
    check(absent ? !(i in holes) : holes[i] === (covered ? 123 : -17), "presence across widening");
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
