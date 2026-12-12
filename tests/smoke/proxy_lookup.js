// Why: Trap presence and the trap value can change independently.
// What: Change handlers and prototypes without replacing the proxy.
// How: Warm direct and nested calls, then introduce an inherited getter,
// revocation during that getter, and a non-callable trap.
// expect-exit: 0
// expect-stdout: proxy lookup ok
function check(ok) { if (!ok) throw new Error("proxy lookup"); }
function expectTypeError(f) {
    try { f(); } catch (e) { check(e instanceof TypeError); return; }
    throw new Error("missing TypeError");
}
function add(n) { return n + this.inc; }
const base = {};
const handler = Object.create(base);
const pair = Proxy.revocable(add, handler);
const f = new Proxy(pair.proxy, {});
const self = {inc: 4};
for (let i = 0; i < 3000; i++) check(f.call(self, i) === i + 4);
handler.apply = (fn, that, a) => a[0] + that.inc + 1;
check(f.call(self, 4) === 9);
handler.apply = () => 10;
check(f.call(self, 4) === 10);
handler.apply = null;
check(f.call(self, 4) === 8);
handler.apply = 0;
expectTypeError(() => f.call(self, 4));
delete handler.apply;
let seen = 0;
Object.defineProperty(base, "apply", {get() {
    ++seen;
    check(this === handler);
    pair.revoke();
    if (typeof $262 !== "undefined" && $262.gc) $262.gc();
    return (fn, that, a) => Reflect.apply(fn, that, a) * 2;
}});
check(f.call(self, 5) === 18 && seen === 1);
expectTypeError(() => f.call(self, 5));
const parent = {get(target, name, receiver) { return receiver === p ? 19 : 0; }};
const changing = {};
const p = new Proxy({x: 3}, changing);
check(p.x === 3);
Object.setPrototypeOf(changing, parent);
check(p.x === 19);
parent.get = undefined;
check(p.x === 3);
Object.defineProperty(changing, "get", {get() { return () => 31; }});
check(p.x === 31);
print("proxy lookup ok");
