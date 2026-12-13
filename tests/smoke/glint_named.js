// Shape changes, reentrant getters and closure cells share the same read
// sites. Keep the sites hot before replacing each kind of property.
// expect-args: --nursery=8
// expect-exit: 0
// expect-stdout: property guards ok
function reader(seed) {
    let last = 0;
    return function read(o) {
        const v = o?.value;
        if (v !== undefined) last = v + seed;
        return last;
    };
}
const read = reader(3);
const other = reader(7);
const proto = {value: 91};
const obj = Object.create(proto);
obj.value = 8;
for (let i = 0; i < 400; i++) {
    obj.value = i;
    if (read(obj) !== i + 3 || other(obj) !== i + 7) throw new Error("capture");
}
if (read(null) !== 402 || other(undefined) !== 406) throw new Error("optional");
delete obj.value;
for (let i = 0; i < 400; i++) {
    if (read(obj) !== 94) throw new Error("inherited");
}
proto.value = 9;
if (read(obj) !== 12) throw new Error("prototype mutation");
Object.defineProperty(proto, "value", {get() { return 10; }});
if (read(obj) !== 13) throw new Error("prototype getter");
Object.setPrototypeOf(obj, {value: 14});
if (read(obj) !== 17) throw new Error("replace prototype");
let count = 0;
Object.defineProperty(obj, "value", {configurable: true, get() {
    count++;
    return other({value: 25});
}});
if (read(obj) !== 35 || count !== 1) throw new Error("reentrant getter");
Object.defineProperty(obj, "value", {value: 16});
if (read(obj) !== 19) throw new Error("back to data");
const wrapped = new Proxy(obj, {get() { count++; return 27; }});
if (read(wrapped) !== 30 || count !== 2) throw new Error("proxy");

function wide(o) { return o.tail; }
const full = {};
for (let i = 0; i < 48; i++) full["p" + i] = i;
full.tail = 0;
for (let i = 0; i < 400; i++) {
    full.tail = i;
    if (wide(full) !== i) throw new Error("overflow");
}
$262.gc();
if (wide(full) !== 399) throw new Error("moved");
Object.defineProperty(full, "tail", {get() { return 44; }});
if (wide(full) !== 44) throw new Error("overflow getter");
function prototypeOf(f) { return f.prototype; }
for (let i = 0; i < 400; i++) {
    const F = function () {};
    if (prototypeOf(F).constructor !== F) throw new Error("lazy prototype");
}

const zero = x => Object.is(x, 0) || Object.is(x, -0);
function compare(a, b) {
    const same = (Object.is(a, b) && !Number.isNaN(a)) || (zero(a) && zero(b));
    if ((a === b) !== same || (a !== b) === same) throw new Error("strict equality");
}
const pool = [0, -0, NaN, 1, 1.5, true, false, null, undefined, "long text", "long " + "text", 1n, BigInt("1"), Symbol(), obj, full, wrapped];
for (let i = 0; i < 4; i++) for (const a of pool) for (const b of pool) compare(a, b);
print("property guards ok");
