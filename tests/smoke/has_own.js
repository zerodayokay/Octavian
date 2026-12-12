// Property tests observe descriptor presence, including accessors and
// non-enumerable keys. A fallback must run traps and coercions once.
// expect-args: --nursery=8
// expect-exit: 0
// expect-stdout: hasOwn ok
const own = Object.hasOwn;
function check(got, expected) {
    if (got !== expected) throw new Error("expected " + expected + ", got " + got);
}
function select(input, defaults) {
    const result = {};
    for (const k in defaults) result[k] = input && own(input, k) ? input[k] : defaults[k];
    return result;
}
let gets = 0;
const inherited = {a: 91, b: 92};
const item = Object.create(inherited);
Object.defineProperty(item, "a", {configurable:true, get(){ return ++gets; }});
const defaults = {a: 11, b: 12};
for (let i = 1; i <= 512; ++i) {
    check(own(item, "a"), true);
    check(item.hasOwnProperty("a"), true);
    check(own(item, "b"), false);
    const result = select(item, defaults);
    check(result.a, i);
    check(result.b, 12);
}
check(gets, 512);
check(select(null, defaults).a, 11);
check(select(undefined, defaults).b, 12);
delete item.a;
check(own(item, "a"), false);
item.a = undefined;
check(own(item, "a"), true);
check(select(item, defaults).a, undefined);
const sym = Symbol("a");
item[sym] = 2;
check(own(item, sym), true);
check(own("abc", "1"), true);
check(own("abc", "3"), false);
check(own({0: true}, "0"), true);
check(own(Object.create(null), "__proto__"), false);
let events = "";
const key = {toString(){ events += "k"; return "a"; }};
const proxy = new Proxy(item, {getOwnPropertyDescriptor(o, k) {
    events += "p";
    return Object.getOwnPropertyDescriptor(o, k);
}});
check(own(proxy, key), true);
check(events, "kp");
check(Object.prototype.hasOwnProperty.call(proxy, key), true);
check(events, "kpkp");
let caught = false;
try { own(null, key); } catch (e) { caught = e instanceof TypeError; }
check(caught, true);
check(events, "kpkp");
let throws = 0;
const bad = new Proxy({}, {getOwnPropertyDescriptor() { ++throws; throw 42; }});
caught = false;
try { own(bad, "a"); } catch (e) { caught = e === 42; }
check(caught, true);
check(throws, 1);
function branch(v) { if (v) return 1; return 0; }
for (let n = 0; n < 300; ++n) {
    check(branch(item), 1);
    check(branch(proxy), 1);
    check(branch(""), 0);
    check(branch("x"), 1);
    check(branch(sym), 1);
    check(branch(0n), 0);
    check(branch(NaN), 0);
}
check(branch($262.IsHTMLDDA), 0);
const peer = $262.createRealm().global;
check(own(peer.Object.create(null), "a"), false);
check(peer.Object.hasOwn(item, "a"), true);
print("hasOwn ok");
