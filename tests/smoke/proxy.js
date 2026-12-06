// Smoke (L3-BI1): Proxy constructor, Proxy.revocable, traps, fallbacks, invariants, and revocation.
// expect-exit: 0
// expect-stdout: function 2 false 2
// expect-stdout: traps 20 true true b,a
// expect-stdout: fallback 10 20 30 true
// expect-stdout: fn 12 77
// expect-stdout: revoke 5 undefined TypeError
// expect-stdout: invariant TypeError
// expect-stdout: no-new TypeError
print(typeof Proxy, Proxy.length, "prototype" in Proxy, Proxy.revocable.length);

var target = { a: 10, b: 2 };
var log = [];
var p = new Proxy(target, {
    get: function (t, k) {
        log.push("get:" + k);
        return t[k] * 2;
    },
    set: function (t, k, v) {
        t[k] = v + 1;
        return true;
    },
    has: function (t, k) {
        return k === "virtual" || (k in t);
    },
    ownKeys: function () {
        return ["b", "a"];
    }
});
Reflect.set(p, "c", 5);
print("traps", Reflect.get(p, "a"), Reflect.has(p, "virtual"), target.c === 6, Reflect.ownKeys(p).join(","));

var plainTarget = { a: 10 };
var passthrough = new Proxy(plainTarget, {});
Reflect.set(passthrough, "b", 20, plainTarget);
Reflect.defineProperty(passthrough, "d", { value: 30, writable: true, enumerable: true, configurable: true });
print("fallback", Reflect.get(passthrough, "a"), plainTarget.b, plainTarget.d,
    Reflect.deleteProperty(passthrough, "a") && !("a" in plainTarget));

function Fn(x) {
    this.x = x;
    return x + 1;
}
var fnProxy = new Proxy(Fn, {
    apply: function (t, thisArg, args) {
        return args[0] + 2;
    },
    construct: function (t, args) {
        return { wrapped: args[0] + 7 };
    }
});
print("fn", Reflect.apply(fnProxy, undefined, [10]), Reflect.construct(fnProxy, [70]).wrapped);

var rev = Proxy.revocable({ x: 5 }, {});
var beforeRevoke = Reflect.get(rev.proxy, "x");
var ret = rev.revoke();
rev.revoke();
var revErr = "ok";
try { Reflect.get(rev.proxy, "x"); } catch (e) { revErr = e.name; }
print("revoke", beforeRevoke, ret, revErr);

var frozen = Object.freeze({ fixed: 1 });
var badProxy = new Proxy(frozen, {
    get: function () { return 999; }
});
var invErr = "ok";
try { Reflect.get(badProxy, "fixed"); } catch (e) { invErr = e.name; }
print("invariant", invErr);

var noNew = "ok";
try { Proxy({}, {}); } catch (e) { noNew = e.name; }
print("no-new", noNew);
