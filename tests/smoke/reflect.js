// Smoke (L3-BI1): Reflect namespace object and all 13 static methods.
// expect-exit: 0
// expect-stdout: object true 3 2 2 3 2 1
// expect-stdout: props true 42 true true 42 false a,b true
// expect-stdout: proto true true true false true false
// expect-stdout: call 15 99 true
// expect-stdout: err TypeError
print(typeof Reflect, Object.getPrototypeOf(Reflect) === Object.prototype,
    Reflect.apply.length, Reflect.construct.length, Reflect.get.length,
    Reflect.set.length, Reflect.has.length, Reflect.ownKeys.length);

var obj = { a: 10 };
var defined = Reflect.defineProperty(obj, "b", { value: 42, writable: true, enumerable: true, configurable: true });
var desc = Reflect.getOwnPropertyDescriptor(obj, "b");
var receiver = { mult: 2 };
var setOk = Reflect.set(obj, "c", 77);
var delOk = Reflect.deleteProperty(obj, "c");
print("props", defined, desc.value, Reflect.has(obj, "a"), Reflect.get(obj, "b") === 42,
    Reflect.get(obj, "b", receiver), Reflect.has(obj, "c"), Reflect.ownKeys(obj).join(","), setOk && delOk);

var base = { inherited: 7 };
var sub = {};
var setProtoOk = Reflect.setPrototypeOf(sub, base);
var extBefore = Reflect.isExtensible(sub);
var prevOk = Reflect.preventExtensions(sub);
var extAfter = Reflect.isExtensible(sub);
var setProtoAfter = Reflect.setPrototypeOf(sub, null);
print("proto", setProtoOk, Reflect.getPrototypeOf(sub) === base, extBefore, extAfter, prevOk, setProtoAfter);

function sum(x, y) {
    return this.base + x + y;
}
function Box(v) {
    this.v = v;
}
function SubBox() {}
SubBox.prototype = { tag: "sub" };
var box = Reflect.construct(Box, [99], SubBox);
print("call", Reflect.apply(sum, { base: 10 }, [2, 3]), box.v, Reflect.getPrototypeOf(box) === SubBox.prototype);

var err = "ok";
try { Reflect.get(42, "a"); } catch (e) { err = e.name; }
print("err", err);
