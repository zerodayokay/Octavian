// Why: A push can grow the store, widen it or call an inherited setter.
// What: Exercise one-argument calls before and after changing the receiver.
// How: Keep old references through a collection and check both the return
// value and length around every mutation.
// expect-exit: 0
// expect-stdout: packed push ok
function check(ok, msg) {
    if (!ok) throw new Error(msg);
}
function put(a, x) { return a.push(x); }
function grow(a, n) {
    for (let i = 0; i < n; i++) {
        const next = a.push({i});
        check(next === i + 1 && a.length === next && a[i].i === i, "append");
    }
}
const a = [];
grow(a, 40000);
if (typeof $262 !== "undefined" && $262.gc) $262.gc();
for (let i = 0; i < a.length; ++i) check(a[i].i === i, "moved");
for (let i = 0; i < 16000; ++i) put(a, {i});
let seen = 0;
const end = a.length;
Object.defineProperty(Array.prototype, end, {
    configurable: true,
    set(value) { if (value.i === 42 && this === a) seen++; }
});
try {
    check(put(a, {i: 42}) === end + 1, "setter length");
    check(!Object.hasOwn(a, end) && seen === 1, "setter");
} finally {
    delete Array.prototype[end];
}
a.shift();
check(put(a, "wide") === end + 1 && a[end] === "wide", "widen");
a.push = x => x.n;
check(put(a, {n: 71}) === 71 && a.length === end + 1, "replacement");
delete a.push;
Object.defineProperty(a, "length", {writable: false});
let bad = false;
try { put(a, {}); } catch (error) { bad = error instanceof TypeError; }
check(bad && a.length === end + 1, "read-only");
const b = [];
for (let i = 0; i < 12000; ++i) check(put(b, i) === i + 1, "integer");
put(b, 1.25);
put(b, {i: 2});
check(b[11999] === 11999 && b[12000] === 1.25 && b[12001].i === 2, "lattice");
print("packed push ok");
