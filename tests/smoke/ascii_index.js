// Why: A cached character can move during a collection. A missing index
// can invoke a getter or convert an object key, even after a long string loop.
// What: Read every ASCII code, including NUL, before and after collection.
// How: Warm one site, collect on the way back, and vary the string and key.
// expect-exit: 0
// expect-stdout: character cache ok
function check(ok) { if (!ok) throw new Error("character cache"); }
function at(s, i) { return s[i]; }
function sweep(s) {
    let sum = 0;
    for (let i = 0; i < 16384; i++) {
        const n = (i * 73) & 127;
        const c = s[n];
        if (c.length !== 1 || c.charCodeAt(0) !== n) throw new Error("moved " + n);
        sum += c.charCodeAt(0);
    }
    return sum;
}
const chars = [];
for (let i = 0; i < 128; i++) chars.push(i);
const text = String.fromCharCode(...chars);
check(sweep(text) === 1040384);
for (let i = 0; i < 8192; i++) check(at(text, i & 127) === String.fromCharCode(i & 127));
if (typeof $262 !== "undefined" && $262.gc) $262.gc();
else if (typeof gc === "function") gc();
check(sweep(text) === 1040384);
check(at("π😀x", 2) === "\ude00" && at("π😀x", 1) === "\ud83d");
check(at("π😀x", 0) === "π" && at("π😀x", 3) === "x");
check(at("a", -0) === "a" && at("ab", "01") === undefined);
check(at("", 0) === undefined && at(text, -1) === undefined);
let hits = 0;
Object.defineProperty(String.prototype, "1", {get() { ++hits; return "from prototype"; }, configurable: true});
check(at("a", 1) === "from prototype" && at("ab", 1) === "b" && hits === 1);
delete String.prototype[1];
check(at("ab", {toString() { ++hits; return "0"; }}) === "a" && hits === 2);
check(at(["x"], 0) === "x" && at({1: "y"}, 1) === "y");
print("character cache ok");
