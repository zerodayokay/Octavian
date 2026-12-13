// Why: A primitive method load still observes replacement and accessors.
// What: Repeated ASCII and UTF-16 searches with live prototype changes.
// How: Check non-default bounds and observable coercions at the warm site.
// expect-exit: 0
// expect-stdout: string search ok
function check(ok, why) { if (!ok) throw new Error(why); }
function find(s, part, bound) { return s.lastIndexOf(part, bound); }
const s = "x".repeat(100) + "/AB/ABA";
for (let i = 0; i < 30000; ++i) {
    const a = i & 1;
    check(find(s, "AB", 103 + a) === (a ? 104 : 101), "bound");
    check(s.indexOf("/") === 100 && s.includes("B/A"), "other methods");
}
check(find(s, "/", 107) === 103 && find(s, "A", 108) === 106, "clamp");
check(find(s, "ABAB", 104) === -1 && find("ababab", "abab", 1) === 0, "overlap");
check(find("small", "larger", 0) === -1 && find("", "", -1) === 0, "length");
check(find(s, "", 103) === 103 && find("x", "x", -200) === 0, "zero");
check(find("с/🙏/é", "/", 3) === 1 && find("🙏", "\uDE4F", 1) === 1, "units");
check(find(s, "AB", NaN) === 104 && find(s, "AB", 103.75) === 101, "numbers");
let steps = "";
const needle = {toString() { steps += "n"; return "A"; }};
const pos = {valueOf() { steps += "p"; return 103; }};
check(find(s, needle, pos) === 101 && steps === "np", "conversion order");
const desc = Object.getOwnPropertyDescriptor(String.prototype, "lastIndexOf");
try {
    String.prototype.lastIndexOf = () => 404;
    check(find(s, "AB", 103) === 404, "new callee");
    let reads = 0;
    Object.defineProperty(String.prototype, "lastIndexOf", {
        get() { ++reads; return desc.value; }, configurable: true
    });
    check(find(s, "AB", 103) === 101 && reads === 1, "accessor");
} finally {
    Object.defineProperty(String.prototype, "lastIndexOf", desc);
}
check(find(s, "AB", 103) === 101, "restored");
print("string search ok");
