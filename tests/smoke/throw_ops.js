// Smoke (L-361; L-378 Q7): assigning to a function's const throws a TypeError (ThrowConstAssign; 9.1.1.1.5), and a
// finally rethrows its block's exception and runs on a break (SwitchCompletion; 03 2.5).
// expect-exit: 0
// expect-stdout: TypeError
// expect-stdout: fin caught
// expect-stdout: 3 fin
function f() {
    const c = 1;
    try { c = 2; } catch (e) { return e instanceof TypeError ? "TypeError" : "other"; }
    return "none";
}
print(f());
var out = "";
try {
    try { throw "x"; } finally { out = "fin"; }
} catch (e) { out = out + " caught"; }
print(out);
function g() {
    var n = 0;
    var s = "";
    while (true) {
        try { n = n + 1; if (n === 3) { break; } } finally { s = " fin"; }
    }
    return n + s;
}
print(g());
