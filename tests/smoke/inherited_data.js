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
// Keep a small method hot in a loop, then replace the holder data and
// force the optimized caller to use its original receiver on a getter.
const root = {tag: "alpha"};
const receiver = Object.create(root);
receiver.label = "gamma";
function tag(o) { return o.tag; }
function match(o, wanted) {
    let matches = 0;
    for (let i = 0; i < 256; i++) if (tag(o) === wanted) matches++;
    return matches;
}
for (let j = 0; j < 80; j++) {
    if (match(receiver, "alpha") !== 256) throw new Error("inlined prototype");
}
root.tag = "beta";
$262.gc();
if (match(receiver, "beta") !== 256) throw new Error("new slot value");
let observed = 0;
Object.defineProperty(root, "tag", {get() { observed++; return this.label; }});
if (match(receiver, "gamma") !== 256 || observed !== 256) throw new Error("getter after inlining");
print("inherited reads ok");
