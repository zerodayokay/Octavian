// Why: ECMA-262 IsArray must propagate revoked proxies before JSON walks any keys.
// What: Exercise the replacer list, a replacer result, and a reviver-mutated sibling.
// How: Wrap a revoked proxy so an incorrect fallback to ownKeys is observable.
// expect-exit: 0
// expect-stdout: TypeError
// expect-stdout: TypeError
// expect-stdout: TypeError
// expect-stdout: TypeError
// expect-stdout: {"bar":2}
var revoked = Proxy.revocable([], {});
revoked.revoke();
var outer = new Proxy(revoked.proxy, {
    ownKeys: function () { print("unexpected ownKeys"); return []; }
});
function expectThrow(fn) {
    try { print("unexpected success", fn()); }
    catch (e) { print(e.name); }
}
expectThrow(function () { return JSON.stringify({ foo: 1 }, revoked.proxy); });
expectThrow(function () { return JSON.stringify({ foo: 1 }, outer); });
expectThrow(function () { return JSON.stringify({}, function () { return outer; }); });
expectThrow(function () {
    return JSON.parse("[0,1]", function (key, value) {
        if (key === "0") this[1] = outer;
        return value;
    });
});
print(JSON.stringify({ foo: 1, bar: 2 }, new Proxy(["bar"], {})));
