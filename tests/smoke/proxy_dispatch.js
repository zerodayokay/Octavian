// Smoke (L3-runtime): live Proxy trap dispatch through Env.proxy (get/set/has/delete/ownKeys/proto/apply/construct).
// expect-exit: 0
// expect-stdout: traps 42 100 true false ok
// expect-stdout: keys a,b 2
// expect-stdout: fn 15 99
var target = { a: 1, b: 2 };
var log = "";
var p = new Proxy(target, {
    get: function (t, k, r) {
        if (k === "x") { return 42; }
        return Reflect.get(t, k, r);
    },
    set: function (t, k, v, r) {
        return Reflect.set(t, k, v * 2, r);
    },
    has: function (t, k) {
        return k === "magic" || (k in t);
    },
    deleteProperty: function (t, k) {
        log = "ok";
        return delete t[k];
    },
    ownKeys: function (t) {
        return Reflect.ownKeys(t);
    }
});
p.v = 50;
var hasMagic = "magic" in p;
var delA = delete p.a;
print("traps", p.x, p.v, hasMagic, "a" in p, log);
print("keys", Object.keys(new Proxy({ a: 1, b: 2 }, {})).join(","), p.b);

var fp = new Proxy(function (x) { this.val = x; }, {
    apply: function (fn, thisArg, args) { return args[0] + 10; },
    construct: function (fn, args, nt) { return { val: args[0] + 90 }; }
});
print("fn", fp(5), (new fp(9)).val);
