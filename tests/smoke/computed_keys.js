// A single computed property site sees many atoms and an occasional
// ordinary string, index, symbol or object. A miss must still coerce once.
// expect-args: --nursery=8
// expect-exit: 0
// expect-stdout: computed keys ok
function read(o, k) { return o[k]; }
function write(o, k, x) { "use strict"; o[k] = x; }
const defaults = {};
for (let i = 0; i < 64; i++) defaults["p" + i] = i;
function copy(source) {
    const out = {};
    for (const k in source) write(out, k, read(source, k));
    return out;
}
for (let i = 0; i < 300; i++) {
    const o = copy(defaults);
    for (let k in o) {
        if (read(o, k) !== defaults[k]) throw new Error("key mismatch");
        write(o, k, i);
    }
    if (o.p0 !== i || o.p63 !== i) throw new Error("different slots");
}
$262.gc();
if (read(copy(defaults), "p63") !== 63) throw new Error("moved overflow");
let effects = 0;
const computed = { [Symbol.toPrimitive]() { effects++; return "p1"; } };
write(defaults, computed, "changed");
if (read(defaults, computed) !== "changed" || effects !== 2) throw new Error("coercion");
const sym = Symbol("p1");
write(defaults, sym, 77);
if (read(defaults, sym) !== 77 || read(defaults, "p1") !== "changed") throw new Error("symbol");
const array = [];
write(array, "2", 80);
write(array, "02", 81);
if (read(array, "2") !== 80 || read(array, "02") !== 81 || array.length !== 3) throw new Error("index");
write(array, "length", 1);
if (read(array, "2") !== undefined || read(array, "length") !== 1) throw new Error("length");

const proto = {};
function fresh(v) {
    const target = Object.create(proto);
    write(target, "key", v);
    return target;
}
for (let i = 0; i < 500; i++) {
    if (read(fresh(i), "key") !== i) throw new Error("transition");
}
let assigned;
Object.defineProperty(proto, "key", {
    set(x) { assigned = x; },
    get() { return 64; }
});
const after = fresh(31);
if (assigned !== 31 || read(after, "key") !== 64 || Object.hasOwn(after, "key")) throw new Error("inherited setter");
const wideProto = {};
function extend(v) {
    const target = Object.create(wideProto);
    for (const k in defaults) write(target, k, defaults[k]);
    write(target, "last", v);
    return target;
}
for (let i = 0; i < 300; i++) {
    const result = extend({n: i});
    if (result.last.n !== i || result.p63 !== 63) throw new Error("overflow transition");
}
const live = extend({n: 22});
$262.gc();
if (live.last.n !== 22) throw new Error("barrier");
Object.defineProperty(wideProto, "last", {set(x) { assigned = x; }});
if (Object.hasOwn(extend(90), "last") || assigned !== 90) throw new Error("overflow setter");

// The setter's descriptor belongs only to the first object. Once it
// removes itself, assignment on the next object uses ordinary attributes.
const once = {};
Object.defineProperty(once, "x", {configurable: true, set(v) {
    delete once.x;
    Object.defineProperty(this, "x", {value: v});
}});
function make(v) {
    const o = Object.create(once);
    o.x = v;
    return Object.getOwnPropertyDescriptor(o, "x");
}
for (let i = 0; i < 4; i++) {
    const d = make(i);
    const expected = i !== 0;
    if (d.value !== i || d.writable !== expected || d.configurable !== expected || d.enumerable !== expected) {
        throw new Error("setter descriptors leaked");
    }
}

const frozen = Object.freeze({key: 7});
let failed = false;
try { write(frozen, "key", 8); } catch (e) { failed = e instanceof TypeError; }
if (!failed || read(frozen, "key") !== 7) throw new Error("read only");
const proxied = new Proxy(defaults, {
    get(o, key) { effects++; return 1 + o[key]; },
    set(o, key, value) { effects++; o[key] = 2 * value; return true; }
});
write(proxied, "p3", 10);
if (read(proxied, "p3") !== 21 || effects !== 4) throw new Error("proxy");
// Warm the same growing store and then intercept an intermediate key.
// A failed guard may not replay a getter or setter.
const base = {};
const probes = Object.keys(defaults);
function copyWide(tag) {
    const result = Object.create(base);
    for (const name of probes) result[name] = {name, tag};
    return result;
}
for (let i = 0; i < 360; ++i) {
    const result = copyWide(i);
    if (result.p0.tag !== i || result.p31.tag !== i || result.p63.tag !== i) throw new Error("wide copy");
}
let setCount = 0;
let getCount = 0;
Object.defineProperty(base, "p15", {configurable: true,
    set(v) {
        if (++setCount !== 1 || v.tag !== 99) throw new Error("repeated overflow setter");
        $262.gc();
        this.saved = v;
    },
    get() { ++getCount; return this.saved; }
});
const intercepted = copyWide(99);
if (Object.hasOwn(intercepted, "p15") || setCount !== 1 || getCount !== 0) throw new Error("overflow interception");
if (intercepted.p15.tag !== 99 || getCount !== 1 || intercepted.p63.name !== "p63") throw new Error("overflow getter");
delete base.p15;
const restored = copyWide(100);
if (!Object.hasOwn(restored, "p15") || restored.p15.tag !== 100) throw new Error("overflow recovery");
$262.gc();
if (restored.p4.name !== "p4" || restored.p40.tag !== 100) throw new Error("overflow reference lost");
// A cached add must stop before invoking a newly installed prototype
// setter. A null prototype is independent of that mutation.
function buildRecord(withProto, value) {
    const obj = withProto ? {} : Object.create(null);
    obj.head = value;
    for (const key of probes) obj[key] = value;
    return obj;
}
for (let i = 0; i < 512; ++i) {
    const obj = buildRecord((i & 1) === 0, i);
    if (obj.head !== i || obj.p10 !== i || obj.p63 !== i) throw new Error("record");
}
const token = {};
let inheritedSetterCalls = 0;
function intercept(value) {
    if (value !== token || this === Object.prototype) throw new Error("wrong receiver");
    ++inheritedSetterCalls;
    $262.gc();
}
for (const key of ["head", "p10"]) {
    Object.defineProperty(Object.prototype, key, {configurable: true, set: intercept});
    try {
        const a = buildRecord(true, token);
        const b = buildRecord(false, token);
        if (Object.hasOwn(a, key) || b[key] !== token || a.p63 !== token) throw new Error("stale add");
    } finally {
        delete Object.prototype[key];
    }
    if (buildRecord(true, token)[key] !== token) throw new Error("missing add");
}
if (inheritedSetterCalls !== 2) throw new Error("setter count");
// A constructor's prototype and the realm's Object.prototype can each
// invalidate a previously absent name.
function Packet(x) { this.payload = x; }
for (let i = 0; i < 480; ++i) {
    if (new Packet(i).payload !== i) throw new Error("packet");
}
for (const holder of [Packet.prototype, Object.prototype]) {
    Object.defineProperty(holder, "payload", {configurable: true, set: intercept});
    try {
        if (Object.hasOwn(new Packet(token), "payload")) throw new Error("stale prototype");
    } finally {
        delete holder.payload;
    }
    if (new Packet(token).payload !== token) throw new Error("restored prototype");
}
if (inheritedSetterCalls !== 4) throw new Error("constructor setter count");
print("computed keys ok");
