// Smoke (L3-BI1): Set constructor, prototype methods, ES2025 set operations, size getter, and SetIterator.
// expect-exit: 0
// expect-stdout: function 0 true true function
// expect-stdout: function get size undefined false true
// expect-stdout: 4 true true 3
// expect-stdout: ops 4 2 1 1 true false false
// expect-stdout: foreach 2,3,4,5
// expect-stdout: iter 2 3 4 true
// expect-stdout: no-new TypeError
print(typeof Set, Set.length, Set.prototype.constructor === Set,
    Object.getPrototypeOf(Set.prototype) === Object.prototype, typeof Set.prototype.keys);
var sizeDesc = Object.getOwnPropertyDescriptor(Set.prototype, "size");
print(typeof sizeDesc.get, sizeDesc.get.name, sizeDesc.set, sizeDesc.enumerable, sizeDesc.configurable);

var s = new Set([1, 2, 2, 3]);
s.add(4);
print(s.size, s.has(2), s.delete(1), s.size);

var other = new Set([3, 4, 5]);
var u = s.union(other);
var i = s.intersection(other);
var d = s.difference(other);
var sd = s.symmetricDifference(other);
print("ops", u.size, i.size, d.size, sd.size - 1, s.isSubsetOf(u), s.isSupersetOf(other), s.isDisjointFrom(other));

var out = [];
u.forEach(function (v) { out.push(v); });
print("foreach", out.join(","));

var it = s.values();
print("iter", it.next().value, it.next().value, it.next().value, it.next().done);

try {
    Set();
    print("no-new", "no throw");
} catch (e) {
    print("no-new", e.name);
}
