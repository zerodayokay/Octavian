// Why: Parameter expressions and nested functions have different variable
// environments. Direct eval must see live cells without leaking new bindings.
// What: Test hoisting conflicts, arguments shadowing and saved references.
// How: Spell out the caller and global values before and after each eval.
// expect-args: --nursery=8
// expect-exit: 0
// expect-stdout: eval scopes ok
function check(ok, label) {
    if (!ok) throw new Error(label);
}
function syntax(fn, label) {
    let caught;
    try { fn(); } catch (e) { caught = e; }
    check(caught instanceof SyntaxError, label);
}
const initial = globalThis.arguments;
function conflict(p = eval("var arguments = 1")) { return p; }
syntax(() => conflict(), "implicit arguments");
function later(p = eval("var last = 2"), last) { return p; }
syntax(() => later(), "later parameter");
const arrow = (p = eval("var arguments = 'param'"), q = () => arguments) => [arguments, q()];
check(arrow().join() === "param,param", "arrow variables");
check(globalThis.arguments === initial, "global arguments");
function exported(p = eval("var fromParameter = 7"), read = () => fromParameter) {
    var fromParameter = 9;
    $262.gc();
    return [read(), fromParameter];
}
check(exported().join() === "7,9", "separate environments");
check(!("fromParameter" in globalThis), "global leak");
function parent() {
    var x = 3;
    const inner = (function() {
        x *= (eval("var x = 2"), 4);
        return x;
    })();
    check(x === 12 && inner === 2, "saved declarative base");
}
parent();
function strictOuter(p) {
    "use strict";
    let local = 3;
    function read() { return eval("local + p"); }
    eval("local += 5");
    $262.gc();
    return read();
}
check(strictOuter(2) === 10, "strict outer cells");
function withArguments() {
    const read = o => { with (o) { return arguments; } };
    arguments = "reassigned";
    return read;
}
const read = withArguments();
$262.gc();
check(read({}) === "reassigned" && read({arguments: "shadow"}) === "shadow", "shared arguments");
function noPartial() {
    const value = 1;
    let error;
    try { eval("var leaked = 3, value = 4"); } catch (e) { error = e; }
    check(error instanceof SyntaxError && value === 1 && typeof leaked === "undefined", "atomic check");
}
noPartial();
const self = function owner() {
    eval("owner = 1");
    check(owner === self, "sloppy function name");
    let caught;
    try { eval("'use strict'; owner = 2"); } catch (e) { caught = e; }
    check(caught instanceof TypeError && owner === self, "strict function name");
    eval("var owner = 7");
    return owner;
};
check(self() === 7, "eval var shadows name");
const named = function outerName() {
    return () => eval("outerName");
};
check(named()() === named, "eval-only function name");
const param = function localName(arg = eval("localName")) {
    var localName = 1;
    return [arg, localName];
};
const pair = param();
check(pair[0] === param && pair[1] === 1, "parameter name");
function nestedEval(p) {
    eval('var p = 3, local = 4; eval("p++; local += 2");');
    check(p === 4 && local === 6 && arguments[0] === 4, "nested eval variables");
    const scope = {hoist: 10, ordinary: 20};
    with (scope) {
        eval("function hoist() { return ordinary; } var ordinary = 30;");
    }
    $262.gc();
    check(scope.hoist === 10 && hoist() === 30, "hoist bypasses with");
    check(scope.ordinary === 30 && ordinary === undefined, "initializer honors with");
    let capture;
    eval('{ function block() { return 42; } capture = () => eval("block"); block = 7; }');
    $262.gc();
    check(block() === 42 && capture() === 7, "block binding and var are distinct");
}
nestedEval(1);
print("eval scopes ok");
