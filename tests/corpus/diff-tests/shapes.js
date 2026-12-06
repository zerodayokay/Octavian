// Objects whose shapes change under a reading site, and property order (diff-tests seed).
function readA(o) { return o.a; }
var objs = [];
for (var i = 0; i < 300; i++) {
  var o = { a: i };
  if (i % 3 === 0) o.b = i;
  if (i % 5 === 0) delete o.a;
  if (i % 7 === 0) o = { b: 1, a: -i };
  objs.push(o);
}
var total = 0, missing = 0;
for (var k = 0; k < objs.length; k++) {
  var v = readA(objs[k]);
  if (v === undefined) missing++; else total += v;
}
print(total, missing);
var p = { z: 1, 2: "two", a: 2, 1: "one", "-1": "neg", b: 3 };
p.c = 4;
delete p.z;
p.z = 5;
print(Object.keys(p).join(","), JSON.stringify(p));
var proto = { inherited: 1 };
var child = Object.create(proto);
child.own = 2;
var seen = [];
for (var key in child) seen.push(key);
print(seen.join(","), child.hasOwnProperty("inherited"), "inherited" in child);
Object.defineProperty(child, "hidden", { value: 3, enumerable: false });
print(Object.keys(child).join(","), Object.getOwnPropertyNames(child).join(","));
