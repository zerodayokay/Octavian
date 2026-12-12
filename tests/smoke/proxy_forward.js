// Why: A handler can acquire traps on its prototype after a long run
// of direct calls, and revocation does not change the proxy's shape.
// What: Check that reads retain their original receiver through both layers.
// How: Warm two kinds of handlers, collect, mutate Object.prototype and revoke.
// expect-exit: 0
// expect-stdout: forwarding ok
function verify(ok) { if (!ok) throw Error("forwarded proxy"); }
function add(x) { return this.value + x; }
const own = Object.create(null);
const pair = Proxy.revocable(add, own);
const outside = new Proxy(pair.proxy, {});
Object.defineProperty(add, "value", {get() { return this === outside ? 7 : 12; }});
const self = {value: 2};
for (let i = 0; i < 2500; i++) {
    verify(outside.call(outside, i) === i + 7);
    verify(outside.call(self, i) === i + 2);
}
$262.gc();
Object.prototype.apply = function (fn, receiver, args) { return 20 + args[0]; };
Object.prototype.get = function (fn, key, receiver) {
    if (key === "value") return 99;
    return Reflect.get(fn, key, receiver);
};
try {
    verify(outside.value === 99 && outside.call(self, 1) === 21);
    verify(pair.proxy.call(self, 1) === 3);
} finally {
    delete Object.prototype.get;
    delete Object.prototype.apply;
}
verify(outside.call(outside, 2) === 9);
own.get = () => 14;
verify(outside.value === 14);
delete own.get;
own.apply = (target, receiver, args) => receiver.value * args[0];
verify(outside.call(self, 3) === 6);
delete own.apply;
verify(outside.call(self, 3) === 5);
pair.revoke();
for (const op of [() => outside.value, () => outside(), () => outside.call(self, 1)]) {
    let caught = false;
    try { op(); } catch (err) { caught = err instanceof TypeError; }
    verify(caught);
}
print("forwarding ok");
