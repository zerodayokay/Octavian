// Why: An optimized method call must honor the actual callee on every invocation.
// What: Exercise table growth, identity keys, replacement methods, proxies and borrowed receivers.
// How: Warm the same sites, change one method at a time, then verify arguments and side effects.
// expect-exit: 0
// expect-stdout: collection calls ok
function check(ok) {
    if (!ok) throw new Error("collection call");
}
const m = new Map(), s = new Set(), wm = new WeakMap(), ws = new WeakSet();
const kept = {}, fresh = {};
wm.set(kept, 7);
ws.add(kept);
function put(map, key, value) { return map.set(key, value); }
function get(map, key) { return map.get(key); }
function add(set, key) { return set.add(key); }
function has(col, key) { return col.has(key); }
function weak(key) { return wm.has(key) && ws.has(key); }
for (let i = 0; i < 16000; ++i) {
    const key = i & 511;
    check(put(m, key, i) === m && get(m, key) === i);
    check(add(s, key) === s && has(s, key) && has(m, key));
    check(weak(kept) && !weak(fresh));
    if (i % 2000 === 0) { m.clear(); s.clear(); }
}
// Large and negative integer probes miss a direct table. The same
// probes must keep working after a mixed write replaces its index.
const direct = new Map();
const primitives = [false, true, undefined, null, -0, 1.25, NaN, Infinity];
for (let i = 0; i < 12000; i++) {
    const key = i & 63, value = primitives[i & 7];
    check(put(direct, key, value) === direct);
    check(has(direct, key) && Object.is(get(direct, key), value));
    check(!has(direct, -1) && get(direct, 2147483647) === undefined);
    if ((i & 255) === 255) direct.clear();
}
for (const key of [-1, 2147483647]) {
    check(put(direct, key, kept) === direct);
    check(has(direct, key) && get(direct, key) === kept);
}
// The key and the value may occupy a single register at the call site.
function putSame(map) {
    for (let n = 0; n < 12000; ++n) map.set(n, n);
    return map.get(11999);
}
check(putSame(m) === 11999);
for (const key of [0, -0, NaN, "nested", kept, fresh, 8n, Symbol("id")]) {
    check(put(m, key, fresh) === m && get(m, key) === fresh && add(s, key) === s && has(s, key));
}
let seen = 0;
const setMethod = Map.prototype.set;
const getMethod = Map.prototype.get;
const addMethod = Set.prototype.add;
const weakMethod = WeakSet.prototype.has;
Map.prototype.set = new Proxy(setMethod, {
    apply(target, self, args) {
        check(self === m && args.length === 2 && args[0] === kept && args[1] === 4);
        seen++;
        return 42;
    }
});
check(put(m, kept, 4) === 42 && seen === 1);
Map.prototype.set = setMethod;
check(get(m, kept) === fresh);
Map.prototype.get = function(k) { check(k === kept && this === m); return 27; };
Set.prototype.add = setMethod.bind(m, "bound");
WeakSet.prototype.has = () => false;
check(get(m, kept) === 27 && add(s, 73) === m && !weak(kept));
Map.prototype.get = getMethod;
Set.prototype.add = addMethod;
WeakSet.prototype.has = weakMethod;
check(get(m, "bound") === 73 && weak(kept));
for (const receiver of [Object.create(Map.prototype), new Proxy(m, {}), {set: setMethod}]) {
    let error;
    try { put(receiver, 1, 2); } catch (e) { error = e; }
    check(error instanceof TypeError);
}
// A getter replacement can keep the same shape. Check the current
// function before reading the live count, even after a prototype hit.
function mapSize(x) { return x.size; }
function setSize(x) { return x.size; }
const counts = new Map(), unique = new Set();
for (let i = 0; i < 8192; ++i) {
    const key = i & 63;
    if (!key) { counts.clear(); unique.clear(); }
    check(mapSize(counts) === key && setSize(unique) === key);
    counts.set(key, i);
    unique.add(key);
    check(mapSize(counts) === key + 1 && setSize(unique) === key + 1);
}
const mapDesc = Object.getOwnPropertyDescriptor(Map.prototype, "size");
const setDesc = Object.getOwnPropertyDescriptor(Set.prototype, "size");
let sizeCalls = 0;
Object.defineProperty(Map.prototype, "size", {
    configurable: true,
    get() {
        check(this === counts);
        ++sizeCalls;
        this.delete(0);
        return mapDesc.get.call(this) + 7;
    }
});
check(mapSize(counts) === 70 && sizeCalls === 1);
Object.defineProperty(Map.prototype, "size", mapDesc);
check(mapSize(counts) === 63);
Object.defineProperty(Set.prototype, "size", {
    configurable: true,
    get() { ++sizeCalls; throw kept; }
});
let thrown;
try { setSize(unique); } catch (err) { thrown = err; }
check(thrown === kept && sizeCalls === 2);
Object.defineProperty(Set.prototype, "size", setDesc);
check(setSize(unique) === 64);
Object.defineProperty(counts, "size", {value: 31, configurable: true});
check(mapSize(counts) === 31);
delete counts.size;
check(mapSize(counts) === 63 && mapSize(new Map()) === 0);
for (const receiver of [Object.create(Map.prototype), new Proxy(counts, {})]) {
    let error;
    try { mapSize(receiver); } catch (err) { error = err; }
    check(error instanceof TypeError);
}
print("collection calls ok");
