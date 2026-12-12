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
// The descriptor can stay an accessor while the pair itself changes.
// Check both the direct and computed sites, including an overflow slot.
const holder = {};
for (let k = 0; k < 24; ++k) holder["field" + k] = k;
const middle = Object.create(holder);
const leaf = Object.create(middle);
leaf.id = 11;
let reads = 0;
function current(o) { return o.current; }
function byKey(o, k) { return o[k]; }
function replaceGetter(get) {
    Object.defineProperty(holder, "current", {configurable: true, get});
}
replaceGetter(function() { ++reads; return this.id; });
for (let n = 0; n < 512; ++n) {
    if (current(leaf) !== 11 || byKey(leaf, "current") !== 11) throw new Error("getter receiver");
}
if (reads !== 1024) throw new Error("getter count");
replaceGetter(function() { ++reads; $262.gc(); return this.id + 3; });
if (current(leaf) !== 14 || byKey(leaf, "current") !== 14 || reads !== 1026) throw new Error("changed getter");
replaceGetter(function() { ++reads; throw this.id; });
let caught = 0;
try { current(leaf); } catch (e) { caught = e; }
if (caught !== 11 || reads !== 1027) throw new Error("repeated throwing getter");
replaceGetter(undefined);
if (current(leaf) !== undefined || byKey(leaf, "current") !== undefined) throw new Error("removed getter");
replaceGetter(function() { ++reads; return 27; });
Object.defineProperty(middle, "current", {value: 28, configurable: true});
if (current(leaf) !== 28 || reads !== 1027) throw new Error("shadowed accessor");
delete middle.current;
if (byKey(leaf, "current") !== 27 || reads !== 1028) throw new Error("restored accessor");
Object.defineProperty(leaf, "current", {configurable: true, get() {
    ++reads;
    return this.id + 31;
}});
for (let n = 0; n < 300; ++n) if (current(leaf) !== 42) throw new Error("own accessor");
Object.defineProperty(leaf, "current", {get() {
    ++reads;
    delete this.current;
    return current(this);
}});
if (current(leaf) !== 27 || reads !== 1330) throw new Error("getter reentry");
const wrapped = new Proxy(leaf, {get(o, k, r) { ++reads; return Reflect.get(o, k, r); }});
if (current(wrapped) !== 27 || reads !== 1332) throw new Error("getter proxy");
// Read through intrinsic links, then change values in place and replace
// a data property with a getter. Keep cross-realm receivers in the mix.
function pushOf(a) { return a.push; }
function testOf(r) { return r.test; }
function sliceOf(s) { return s.slice; }
const list = [];
const pattern = /tag/;
const oldPush = Array.prototype.push;
const oldTest = RegExp.prototype.test;
const oldSlice = String.prototype.slice;
for (let i = 0; i < 420; ++i) {
    if (pushOf(list) !== oldPush || testOf(pattern) !== oldTest || sliceOf("item") !== oldSlice) {
        throw new Error("intrinsic lookup");
    }
}
const replacement = function() { return 11; };
const otherGlobal = $262.createRealm().global;
const otherList = new otherGlobal.Array();
const otherPattern = new otherGlobal.RegExp("tag");
try {
    Array.prototype.push = replacement;
    RegExp.prototype.test = replacement;
    String.prototype.slice = replacement;
    if (pushOf(list) !== replacement || testOf(pattern) !== replacement || sliceOf("item") !== replacement) {
        throw new Error("method replacement");
    }
    if (pushOf(otherList) !== otherGlobal.Array.prototype.push || testOf(otherPattern) !== otherGlobal.RegExp.prototype.test) {
        throw new Error("foreign method");
    }
    const boxed = Object("item");
    boxed.slice = oldSlice;
    if (sliceOf(boxed) !== oldSlice || sliceOf("item") !== replacement) throw new Error("boxed method");
    let stringVisits = 0;
    Object.defineProperty(String.prototype, "slice", {configurable: true, get() {
        "use strict";
        if (this !== "item") throw new Error("primitive getter receiver");
        ++stringVisits;
        return oldSlice;
    }});
    if (sliceOf("item") !== oldSlice || stringVisits !== 1) throw new Error("primitive getter");
    list.push = oldPush;
    if (pushOf(list) !== oldPush) throw new Error("shadowed method");
    delete list.push;
    let visits = 0;
    Object.defineProperty(Array.prototype, "push", {configurable: true, get() {
        if (this !== list) throw new Error("intrinsic receiver");
        ++visits;
        $262.gc();
        return oldPush;
    }});
    if (pushOf(list) !== oldPush || visits !== 1) throw new Error("intrinsic getter");
} finally {
    Object.defineProperty(Array.prototype, "push", {value: oldPush, writable: true, configurable: true});
    RegExp.prototype.test = oldTest;
    Object.defineProperty(String.prototype, "slice", {value: oldSlice, writable: true, configurable: true});
}
print("inherited reads ok");
