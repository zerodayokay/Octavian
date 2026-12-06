// Smoke (L3-BI1): all 15 well-known symbols on Symbol, Symbol.prototype, [Symbol.toStringTag], [Symbol.iterator], [Symbol.species], [Symbol.toPrimitive], [Symbol.hasInstance].
// expect-exit: 0
// expect-stdout: wks 15 15 false false false Symbol.iterator Symbol(Symbol.iterator) true Symbol undefined
// expect-stdout: prim 10:number 10:string 10:default
// expect-stdout: hasinst true false
// expect-stdout: tags Math JSON Reflect Atomics Map Set ArrayBuffer DataView Int8Array Promise BigInt Array Iterator String MapSet IteratorHelper
// expect-stdout: iters true 1,2 10,20 a,b 30,40 1
// expect-stdout: species true true true true true
// expect-stdout: date 0
var wks = [
    Symbol.asyncDispose,
    Symbol.asyncIterator,
    Symbol.dispose,
    Symbol.hasInstance,
    Symbol.isConcatSpreadable,
    Symbol.iterator,
    Symbol.match,
    Symbol.matchAll,
    Symbol.replace,
    Symbol.search,
    Symbol.species,
    Symbol.split,
    Symbol.toPrimitive,
    Symbol.toStringTag,
    Symbol.unscopables
];
var distinct = 0;
var allSym = true;
for (var i = 0; i < wks.length; i++) {
    if (typeof wks[i] !== "symbol") {
        allSym = false;
    }
    var dup = false;
    for (var j = 0; j < i; j++) {
        if (wks[j] === wks[i]) {
            dup = true;
        }
    }
    if (!dup) {
        distinct = distinct + 1;
    }
}
var iterDesc = Object.getOwnPropertyDescriptor(Symbol, "iterator");
print("wks",
    wks.length,
    allSym ? distinct : 0,
    iterDesc.writable,
    iterDesc.enumerable,
    iterDesc.configurable,
    Symbol.iterator.description,
    Symbol.prototype.toString.call(Symbol.iterator),
    Symbol.prototype[Symbol.toPrimitive].call(Symbol.iterator) === Symbol.iterator,
    Symbol.prototype[Symbol.toStringTag],
    Symbol.keyFor(Symbol.iterator));

var primObj = {
    [Symbol.toPrimitive]: function (hint) {
        return hint === "string" ? "10:string" : (hint === "default" ? "10:default" : 10);
    }
};
print("prim", (+primObj) + ":number", String(primObj), "" + primObj);

function CustomType() {}
Object.defineProperty(CustomType, Symbol.hasInstance, {
    value: function (v) { return !!(v && v.ok); }
});
print("hasinst", ({ ok: true }) instanceof CustomType, ({ ok: false }) instanceof CustomType);

var arrItTag = [1][Symbol.iterator]()[Symbol.toStringTag];
var mapItTag = new Map().entries()[Symbol.toStringTag];
var setItTag = new Set().values()[Symbol.toStringTag];
var helperTag = Iterator.from([1]).map(function (x) { return x; })[Symbol.toStringTag];
print("tags",
    Math[Symbol.toStringTag],
    JSON[Symbol.toStringTag],
    Reflect[Symbol.toStringTag],
    Atomics[Symbol.toStringTag],
    Map.prototype[Symbol.toStringTag],
    Set.prototype[Symbol.toStringTag],
    ArrayBuffer.prototype[Symbol.toStringTag],
    DataView.prototype[Symbol.toStringTag],
    new Int8Array(1)[Symbol.toStringTag],
    Promise.prototype[Symbol.toStringTag],
    BigInt(1)[Symbol.toStringTag],
    arrItTag === "Array Iterator" ? "Array" : arrItTag,
    Iterator.prototype[Symbol.toStringTag],
    String.prototype ? Object.getPrototypeOf("")[Symbol.toStringTag] || "String" : "bad",
    (mapItTag === "Map Iterator" && setItTag === "Set Iterator") ? "MapSet" : "bad",
    helperTag === "Iterator Helper" ? "IteratorHelper" : helperTag);

var aIt = [1, 2][Symbol.iterator]();
var mIt = new Map([[10, 20]])[Symbol.iterator]();
var sIt = new Set(["a", "b"])[Symbol.iterator]();
var tIt = Int32Array.of(30, 40)[Symbol.iterator]();
var iterSelf = Iterator.from([1]);
print("iters",
    Array.prototype[Symbol.iterator] === Array.prototype.values,
    aIt.next().value + "," + aIt.next().value,
    mIt.next().value.join(","),
    sIt.next().value + "," + sIt.next().value,
    tIt.next().value + "," + tIt.next().value,
    iterSelf[Symbol.iterator]() === iterSelf ? 1 : 0);

var TypedArray = Object.getPrototypeOf(Int8Array);
print("species",
    RegExp[Symbol.species] === RegExp,
    Map[Symbol.species] === Map,
    Set[Symbol.species] === Set,
    ArrayBuffer[Symbol.species] === ArrayBuffer,
    TypedArray[Symbol.species] === TypedArray);

print("date", new Date(0)[Symbol.toPrimitive]("number"));
