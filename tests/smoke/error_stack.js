// Smoke (L3-40): Error.prototype.stack accessor, lazy formatting/caching, setter, and Error.captureStackTrace.
// expect-exit: 0
// expect-stdout: function get stack 0 function set stack 1 false true
// expect-stdout: true true true
// expect-stdout: cached true
// expect-stdout: setter custom
// expect-stdout: non-error undefined
// expect-stdout: non-obj TypeError
// expect-stdout: capture true true false
var desc = Object.getOwnPropertyDescriptor(Error.prototype, "stack");
print(typeof desc.get, desc.get.name, desc.get.length, typeof desc.set, desc.set.name, desc.set.length, desc.enumerable, desc.configurable);

function innerBoom() {
    return new TypeError("bad arg");
}
function outerCaller() {
    return innerBoom();
}
var err = outerCaller();
var s1 = err.stack;
var s2 = err.stack;
print(s1.indexOf("TypeError: bad arg") === 0, s1.indexOf("at innerBoom") >= 0, s1.indexOf("at outerCaller") >= 0);
print("cached", s1 === s2);

err.stack = "custom";
print("setter", err.stack);

print("non-error", desc.get.call({}));
try {
    desc.get.call(42);
    print("non-obj", "no throw");
} catch (e) {
    print("non-obj", e.name);
}

var target = {};
function MyErr() {
    Error.captureStackTrace(target, MyErr);
}
function entryFn() {
    MyErr();
}
entryFn();
var td = Object.getOwnPropertyDescriptor(target, "stack");
print("capture", target.stack.indexOf("at entryFn") >= 0, target.stack.indexOf("at MyErr") === -1, td.enumerable);
