// Why: grouping, abrupt exits and changes to scope must preserve the
// reference and completion values selected by the surrounding expression.
// What: receiver identity, short circuiting, var targets and empty finally.
// How: exercise side effects at the boundary in both execution modes.
// expect-args: --nursery=8
// expect-exit: 0
// expect-stdout: expression boundaries ok
function check(ok, label) {
    if (!ok) throw new Error(label);
}
const obj = { method() { return this; }, x: 1 };
check((obj?.method)() === obj && (obj?.["method"])?.() === obj, "receiver");
let calls = 0;
let error;
try { (null?.method)(calls++); } catch (e) { error = e; }
check(error instanceof TypeError && calls === 1, "ordinary call");
(null?.method)?.(calls++);
check(calls === 1, "optional call");
let count = 0;
function left() {
    ++count;
    return {valueOf() { throw new Error("coerced call result"); }};
}
function right() { throw new Error("evaluated RHS"); }
for (const source of ["left() = right()", "(left()) += right()", "++left()",
                      "left()--", "for(left() in [1]){}", "for(left() of [1]){}"]) {
    try { eval(source); throw new Error("bad target"); }
    catch (e) { check(e instanceof ReferenceError, source); }
}
check(count === 6, "call target count");
for (const source of ["'use strict'; left() = 1", "left() &&= 1", "[left()] = [1]"]) {
    try { eval(source); throw new Error("accepted invalid target"); }
    catch (e) { check(e instanceof SyntaxError, source); }
}
check(count === 6, "early error called function");
check(typeof (((missingName))) === "undefined", "typeof");
with (obj) { var x = delete obj.x; }
check(obj.x === true && x === undefined, "early var target");
with (obj) {
    var {a: x} = { get a() { delete obj.x; $262.gc(); return 42; } };
}
check(obj.x === 42 && x === undefined, "early property target");
(function () {
    "use strict";
    let caught;
    try { formerlyMissing = (globalThis.formerlyMissing = 5); }
    catch (e) { caught = e; }
    check(caught instanceof ReferenceError && formerlyMissing === 5, "global target");
})();
check(eval("outer: try { 39; } finally { break outer; }") === undefined, "empty");
check(eval("outer: try { 39; } finally { 21; break outer; }") === 21, "abrupt");
check(eval("try { 39; } finally { 21; }") === 39, "normal");
try { eval("using bad = null;"); throw new Error("using accepted"); }
catch (e) { check(e instanceof SyntaxError, "eval using"); }
let sync = true;
async function exit(skip) {
    done: {
        if (skip) break done;
        await using holder = null;
    }
    return sync;
}
const before = exit(true);
const after = exit(false);
sync = false;
Promise.all([before, after]).then(([a,b]) => {
    if (a && !b) print("expression boundaries ok");
    else print("wrong disposal order");
});
