// Why: declaring functions in global code must respect existing properties.
// What: failed instantiation is atomic and functions replace accessors safely.
// How: inspect real descriptors and mix direct eval, indirect eval and Scripts.
// expect-args: --nursery=8
// expect-exit: 0
// expect-stdout: global instantiation ok
function check(ok, label) {
    if (!ok) throw new Error(label);
}
function rejects(f, label) {
    try { f(); } catch (e) { check(e instanceof TypeError, label); return; }
    throw new Error("did not reject " + label);
}
let setterCalls = 0;
Object.defineProperty(this, "replaceMe", {
    set(v) { ++setterCalls; }, configurable: true
});
Object.defineProperty(this, "readOnly", { value: 0, enumerable: true });
rejects(() => $262.evalScript("var before; function readOnly() {}"), "script");
rejects(() => (0, eval)("function other() {} var NaN; function NaN() {}"), "eval");
check(!Object.hasOwn(this, "before") && !Object.hasOwn(this, "other"), "rollback");
eval("function replaceMe() { return 6; }");
let d = Object.getOwnPropertyDescriptor(this, "replaceMe");
check(!setterCalls && d.configurable && d.enumerable && d.writable && d.value() === 6, "eval");
Object.preventExtensions(this);
$262.evalScript("function replaceMe() { return 7; }");
d = Object.getOwnPropertyDescriptor(this, "replaceMe");
check(!d.configurable && d.enumerable && d.writable && replaceMe() === 7, "script");
rejects(() => (0, eval)("var neverAdded"), "unavailable var");
rejects(() => $262.evalScript("function neverAdded() {}"), "unavailable function");
print("global instantiation ok");
