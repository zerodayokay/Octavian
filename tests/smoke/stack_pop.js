// Why: Parser stacks alternate between zero and one element.
// What: The returned value must survive a collection, and a missing own
// element must consult the prototype even after thousands of fast pops.
// How: Use shifted stores, primitive and object slots and an inherited getter.
// expect-exit: 0
// expect-stdout: stack pop ok
function check(ok) { if (!ok) throw Error("array stack"); }
function roundTrip(s, item) {
    const n = s.length;
    check(s.push(item) === n + 1);
    const result = s.pop();
    check(s.length === n && Object.is(result, item));
    return result;
}
const stack = [];
let top;
for (let i = 0; i < 4800; i++) top = roundTrip(stack, {i});
$262.gc();
check(top.i === 4799 && stack.length === 0);
for (const item of [1, -0, NaN, true, 1n, null, undefined, "z", Symbol()]) {
    const a = [item, item, item];
    a.shift();
    roundTrip(a, item);
    check(Object.is(a.pop(), item) && a.length === 1);
}
let calls = 0;
const proto = Object.create(Array.prototype);
Object.defineProperty(proto, 0, {get() { calls++; return this === stack ? 42 : -1; }});
stack.length = 1;
Object.setPrototypeOf(stack, proto);
check(stack.pop() === 42 && calls === 1 && stack.length === 0);
const fixed = Object.seal([top]);
let denied = false;
try { fixed.pop(); } catch (e) { denied = e instanceof TypeError; }
check(denied && fixed.length === 1 && fixed[0] === top);
print("stack pop ok");
