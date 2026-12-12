// Why: iterators must preserve insertion order when clear releases the backing table.
// What: check live and exhausted iterators, frozen keys and invalid weak keys.
// How: clear twice, delete and reinsert, then repeat the lookups after another growth.
// expect-exit: 0
// expect-stdout: collections ok
function check(value) {
    if (!value) throw new Error("collection mismatch");
}
function refill(c, put) {
    for (let i = 0; i < 256; ++i) put(i);
    const keys = c.keys();
    for (let i = 0; i < 128; ++i) check(keys.next().value === i);
    c.clear();
    c.clear();
    put(1);
    put(2);
    check(c.delete(1) && !c.delete(1));
    put(1);
    check(keys.next().value === 2);
    check(keys.next().value === 1);
    check(keys.next().done);
    for (let i = 0; i < 256; ++i) put(i);
    check(c.size === 256 && keys.next().done);
    const seen = [];
    c.forEach((v, k) => {
        seen.push(k);
        if (seen.length === 1) {
            c.clear();
            put(1);
            put(3);
        }
    });
    check(seen.join() === "2,1,3");
}
const map = new Map(), set = new Set();
refill(map, k => map.set(k, k));
refill(set, k => set.add(k));

const wm = new WeakMap(), ws = new WeakSet();
const frozen = Object.freeze({ key: "frozen" });
const proxy = Proxy.revocable({}, {});
proxy.revoke();
for (const key of [frozen, proxy.proxy, Object.preventExtensions({})]) {
    for (const c of [map, set, wm, ws]) check(!c.has(key) && !c.delete(key));
    check(map.get(key) === undefined && wm.get(key) === undefined);
    map.set(key, 7);
    wm.set(key, 7);
    set.add(key);
    ws.add(key);
    check(map.get(key) === 7 && wm.get(key) === 7);
    for (const c of [map, set, wm, ws]) check(c.has(key) && c.delete(key));
}
for (const key of [null, 1, undefined, Symbol.for("registered"), "x"]) {
    check(!wm.has(key) && !ws.has(key));
    check(!wm.delete(key) && !ws.delete(key) && wm.get(key) === undefined);
}
print("collections ok");
