// A receiver may keep its shape while a prototype's data changes.
// expect-args: --nursery=8
// expect-exit: 0
// expect-stdout: inherited reads ok
const immediate = {count: 1};
const first = Object.create(immediate);
first.marker = 23;
const other = Object.create({count: 41});
function count(o) { return o.count; }
for (let i = 0; i < 1000; i++) {
    immediate.count = i;
    if (count(first) !== i) throw new Error("stale data");
}
$262.gc();
if (count(first) !== 999) throw new Error("moved prototype");
if (count(other) !== 41 || count(first) !== 999) throw new Error("different holder");
let gets = 0;
Object.defineProperty(immediate, "count", { get() { gets++; return this.marker; } });
if (count(first) !== 23 || gets !== 1) throw new Error("receiver in getter");
Object.defineProperty(first, "count", {value: -1, configurable: true});
if (count(first) !== -1 || gets !== 1) throw new Error("shadow");
delete first.count;
if (count(first) !== 23 || gets !== 2) throw new Error("unshadow");

const wide = {};
for (let i = 0; i < 48; i++) wide["k" + i] = i;
wide.name = "initial";
function readName(o) { return o.name; }
const child = Object.create(wide);
for (let i = 0; i < 1000; i++) {
    wide.name = i;
    if (readName(child) !== i) throw new Error("overflow slot");
}
$262.gc();
if (readName(child) !== 999) throw new Error("moved overflow");
Object.defineProperty(wide, "name", { get() { return 17; } });
if (readName(child) !== 17) throw new Error("changed descriptor");
Object.setPrototypeOf(child, {name: 42});
if (readName(child) !== 42) throw new Error("changed prototype");
print("inherited reads ok");
