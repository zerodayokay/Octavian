// Smoke (L3-BI1): %TypedArray.prototype% methods and %ArrayIteratorPrototype%.next (keys, values, entries).
// expect-exit: 0
// expect-stdout: at-fill-copy 40 10 9,9,30,40 1,2,1,2,5
// expect-stdout: rev-set-slice 5,4,3,2,1 0,10,20,10,20 10,20 10,99,30
// expect-stdout: sub-with-torev 2,3 1,99,3 3,2,1
// expect-stdout: walk true false 4 3 2 1
// expect-stdout: map-filter-reduce 20,40,60 20,30 160 110
// expect-stdout: search true true false 2 3 -1
// expect-stdout: join 1|2|3 1,2,3 1,2,3
// expect-stdout: sort -2,0,3,NaN 1,0,3,-2 3,1,0,-2
// expect-stdout: iter 0,1,2,true 10,20,30,true 0:10,1:20,2:30,true true TypeError
var a = Int32Array.of(10, 20, 30, 40);
var atEnd = a.at(-1);
var atStart = a.at(0);
a.fill(9, 0, 2);
var cw = Uint8Array.of(1, 2, 3, 4, 5);
cw.copyWithin(2, 0, 2);
print("at-fill-copy", atEnd, atStart, a.join(","), cw.join(","));

var r = Int16Array.of(1, 2, 3, 4, 5);
r.reverse();
var base = new Uint8Array(5);
base.set(Uint8Array.of(10, 20, 30), 1);
base.set(base.subarray(1, 3), 3);
var sl = base.slice(1, 3);
var slMut = Int32Array.of(10, 20, 30);
slMut.set({ length: 1, 0: 99 }, 1);
print("rev-set-slice", r.join(","), base.join(","), sl.join(","), slMut.join(","));

var orig = Int32Array.of(1, 2, 3);
var sub = orig.subarray(1);
var withArr = orig.with(1, 99);
var revArr = orig.toReversed();
print("sub-with-torev", sub.join(","), withArr.join(","), revArr.join(","));

var nums = Int32Array.of(1, 2, 3, 4);
var visited = 0;
nums.forEach(function (v) { visited = visited + v; });
print("walk",
    nums.every(function (v) { return v > 0; }),
    nums.some(function (v) { return v > 10; }),
    nums.find(function (v) { return v > 2 && v % 2 === 0; }) + (visited - 10),
    nums.findIndex(function (v) { return v === 4; }),
    nums.findLast(function (v) { return v < 3; }),
    nums.findLastIndex(function (v) { return v === 2; }));

var src = Int32Array.of(10, 20, 30);
var mapped = src.map(function (x) { return x * 2; });
var filtered = src.filter(function (x) { return x >= 20; });
var redL = src.reduce(function (acc, x) { return acc + x; }, 100);
var redR = src.reduceRight(function (acc, x) { return acc + x; }, 50);
print("map-filter-reduce", mapped.join(","), filtered.join(","), redL, redR);

var f = Float64Array.of(1, NaN, 0, -0, 2);
print("search",
    f.includes(NaN),
    f.includes(-0),
    f.includes(99),
    f.indexOf(0),
    f.lastIndexOf(-0),
    f.indexOf(NaN));

var j = Uint16Array.of(1, 2, 3);
print("join", j.join("|"), j.toString(), j.toLocaleString());

var s = Float64Array.of(3, -2, NaN, -0);
s.sort();
var u = Int32Array.of(1, 0, 3, -2);
var ts = u.toSorted(function (x, y) { return y - x; });
print("sort", s.join(","), u.join(","), ts.join(","));

var itSrc = Int32Array.of(10, 20, 30);
var ki = itSrc.keys();
var kOut = [ki.next().value, ki.next().value, ki.next().value, ki.next().done];
var vi = itSrc.values();
var vOut = [vi.next().value, vi.next().value, vi.next().value, vi.next().done];
var ei = itSrc.entries();
var e0 = ei.next().value;
var e1 = ei.next().value;
var e2 = ei.next().value;
var e3 = ei.next();
var iterProto = Object.getPrototypeOf(ki);
var badIter = "ok";
try { iterProto.next.call({}); } catch (e) { badIter = e.name; }
print("iter",
    kOut.join(","),
    vOut.join(","),
    e0[0] + ":" + e0[1] + "," + e1[0] + ":" + e1[1] + "," + e2[0] + ":" + e2[1] + "," + e3.done,
    Object.getPrototypeOf(iterProto) === Iterator.prototype,
    badIter);
