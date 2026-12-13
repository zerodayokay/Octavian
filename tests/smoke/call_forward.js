// Why: A hot call site must still honor the function's current call property.
// What: Forward this and the full argument list through ordinary and nested calls.
// How: Warm the site, replace call twice, then revoke a proxy and collect mid-call.
// expect-exit: 0
// expect-stdout: call forwarding ok
function check(ok) { if (!ok) throw Error("forwarded call"); }
function add(a, b) { "use strict"; return this.x + a + b; }
function invoke(fn, o, a, b) { return fn.call(o, a, b); }
function nested(fn, o, a, b) { return Function.prototype.call.call(fn, o, a, b); }
const at = {x: 13};
for (let i = 0; i < 3000; i++) {
    check(invoke(add, at, i, 2) === i + 15);
    check(nested(add, at, i, 2) === i + 15);
}
add.call = function (o, a, b) { return this === add ? o.x + a * b : -1; };
check(invoke(add, at, 3, 5) === 28);
check(nested(add, at, 3, 5) === 21);
delete add.call;
const original = Function.prototype.call;
let seen;
try {
    Function.prototype.call = function () { return this; };
    seen = invoke(add, at, 1, 2);
} finally { Function.prototype.call = original; }
check(seen === add);
const pair = Proxy.revocable(add, {apply(fn, self, args) { return self.x - args[1]; }});
check(invoke(pair.proxy, at, 3, 5) === 8);
pair.revoke();
for (const bad of [pair.proxy, class {}, {call: original}]) {
    let threw = false;
    try { invoke(bad, at, 3, 5); } catch (e) { threw = e instanceof TypeError; }
    check(threw);
}
function last() {
    $262.gc();
    return [this, arguments.length, arguments[0], arguments[arguments.length - 1]];
}
const many = Array.from({length: 85}, (_, i) => ({i}));
const r = last.call(at, ...many);
check(r[0] === at && r[1] === many.length && r[2] === many[0] && r[3] === many[84]);
check(invoke(add, at, 3, 5) === 21);
print("call forwarding ok");
