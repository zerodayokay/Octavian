// Why: Changing the index of an ordered collection must preserve every iterator.
// What: Refill integer tables, overwrite, delete, add references and clear.
// How: Compare iteration order, key identity and the result of a suspended next.
// expect-exit: 0
// expect-stdout: ordered indexes ok
function check(ok, label) {
    if (!ok) throw new Error(label);
}
function fill(m, s, mask, seed) {
    for (let i = 0; i <= mask; ++i) {
        const k = (i + seed) & mask;
        check(m.set(k, i) === m && s.add(k) === s, "receiver");
    }
    for (let i = 0; i <= mask; ++i) {
        const k = (i + seed) & mask;
        m.set(k, -i);
        s.add(k);
        check(s.has(k) && Object.is(m.get(k), -i), "replace");
    }
}
const m = new Map(), s = new Set();
for (let j = 0; j < 125; ++j) {
    m.clear();
    s.clear();
    fill(m, s, 127, j);
}
for (const size of [2, 4, 16, 128, 4096, 8192]) {
    m.clear();
    s.clear();
    fill(m, s, size - 1, 1);
    const a = m.entries(), b = s.keys();
    check(a.next().value[0] === 1 && b.next().value === 1, "initial order");
    check(m.has(-0) && s.has(-0) && !m.has(size) && !s.has(-1), "lookup");
    const setCopy = s.union(new Set([-0, size + 1]));
    check(setCopy.size === size + 1 && setCopy.has(0), "copy");
    const obj = {value: size};
    m.set(0, obj);
    s.add(obj);
    check(s.delete(1) && m.delete(1), "delete");
    s.add(1);
    m.set(1, size);
    if (typeof $262 !== "undefined" && $262.gc) $262.gc();
    for (let k = 2; k < size; ++k) {
        check(a.next().value[0] === k && b.next().value === k, "resume");
    }
    check(a.next().value[1] === obj && b.next().value === 0, "last");
    check(b.next().value === obj, "reference");
    m.clear();
    s.clear();
    m.set(42, 9);
    s.add(42);
    check(a.next().value[0] === 42 && b.next().value === 42, "clear");
    check(a.next().done && b.next().done, "end");
}
print("ordered indexes ok");
