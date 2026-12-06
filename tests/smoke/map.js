// Smoke (L3-BI1): Map constructor, prototype methods, getOrInsert/Computed, groupBy, size getter, and MapIterator.
// expect-exit: 0
// expect-stdout: function 0 true true true
// expect-stdout: function get size undefined false true
// expect-stdout: 3 2 true true 2
// expect-stdout: upsert 42 100
// expect-stdout: foreach b=2,c=42,d=100
// expect-stdout: iter b:2 c:42 d:100 true
// expect-stdout: groupby 2 1,3 2
// expect-stdout: no-new TypeError
print(typeof Map, Map.length, Map.prototype.constructor === Map,
    Object.getPrototypeOf(Map.prototype) === Object.prototype,
    typeof Map.prototype.entries === "function");
var sizeDesc = Object.getOwnPropertyDescriptor(Map.prototype, "size");
print(typeof sizeDesc.get, sizeDesc.get.name, sizeDesc.set, sizeDesc.enumerable, sizeDesc.configurable);

var m = new Map([["a", 1], ["b", 2]]);
m.set("c", 3);
print(m.size, m.get("b"), m.has("c"), m.delete("a"), m.size);
m.set("c", m.getOrInsert("c", 99) + 39);
var v = m.getOrInsertComputed("d", function (k) { return k === "d" ? 100 : 0; });
print("upsert", m.get("c"), v);

var log = [];
m.forEach(function (val, key) { log.push(key + "=" + val); });
print("foreach", log.join(","));

var it = m.entries();
print("iter", it.next().value.join(":"), it.next().value.join(":"), it.next().value.join(":"), it.next().done);

var grouped = Map.groupBy([1, 2, 3], function (n) { return n % 2 === 0 ? "even" : "odd"; });
print("groupby", grouped.size, grouped.get("odd").join(","), grouped.get("even").join(","));

try {
    Map();
    print("no-new", "no throw");
} catch (e) {
    print("no-new", e.name);
}
