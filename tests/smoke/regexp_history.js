// Why: successful matches in native and interpreted code must agree on RegExp statics.
// What: rooted lazy captures, realm/subclass boundaries and Annex B identity escapes.
// How: exercise hot exec/test sites, replace the input and collect between reads.
// expect-args: --nursery=8
// expect-exit: 0
// expect-stdout: regexp history ok
function check(v, label) { if (!v) throw new Error(label); }
function throws(f, ctor) {
    try { f(); } catch (error) { check(error instanceof ctor, "wrong error"); return; }
    throw new Error("expected throw");
}
check(RegExp.input === "" && RegExp.lastMatch === "" && RegExp.$9 === "", "initial");
const source = "a😀" + "xy".repeat(1024) + "Bar!é";
const result = /(?<first>B)(a)(r)/d.exec(source);
result[1] = "mutated";
$262.gc();
check(RegExp.$_ === source && RegExp.input === source, "subject");
check(RegExp.lastMatch === "Bar" && RegExp["$&"] === "Bar", "match");
check(RegExp.leftContext === source.slice(0, -5) && RegExp["$`"] === RegExp.leftContext, "left");
check(RegExp.rightContext === "!é" && RegExp["$'"] === "!é", "right");
check(RegExp.$1 === "B" && RegExp.$2 === "a" && RegExp.$3 === "r" && RegExp.$9 === "", "captures");
check(RegExp.$3 === RegExp.lastParen && RegExp["$+"] === "r", "last");
RegExp.$_ = { toString() { return "override"; } };
$262.gc();
check(!/absent/.test(source) && RegExp.input === "override" && RegExp.$1 === "B", "failed match");
throws(() => { RegExp.input = Symbol(); }, TypeError);
check(RegExp.input === "override", "throwing setter");
check(/(a)(b)(c)(d)(e)(f)(g)(h)(i)(j)/.test("abcdefghij"), "ten groups");
check(RegExp.input === "abcdefghij" && RegExp.$9 === "i" && RegExp.lastParen === "j", "beyond nine");
check(/(a)(b)?/.test("a") && RegExp.$2 === "" && RegExp.lastParen === "", "unmatched group");
class Derived extends RegExp {}
const derived = new Derived("(abc)");
Object.setPrototypeOf(derived, RegExp.prototype);
check(derived.test("abc"), "subclass match");
throws(() => RegExp.lastMatch, TypeError);
throws(() => derived.compile("b"), TypeError);
RegExp.input = 42;
check(RegExp.$_ === "42", "input after invalidation");
throws(() => RegExp.$1, TypeError);
check(/(a)/.test("a") && RegExp.$1 === "a", "reset");
const Foreign = $262.createRealm().global.RegExp;
const other = new Foreign("(b)");
check(other.test("bb") && Foreign.$1 === "b" && RegExp.$1 === "a", "realm isolation");
RegExp.prototype.exec.call(other, "ab");
check(RegExp.input === "a" && Foreign.input === "bb", "borrowed exec");
throws(() => RegExp.prototype.compile.call(other, "z"), TypeError);
check(/\k<a>+/.exec("xxk<a>>>")[0] === "k<a>>>", "identity escape");
check(/\k<word>(?<word>foo)/.test("foo"), "forward reference");
check(/\k<x>[(?<x>)]/.test("k<x>("), "class characters");
check(/(?<=k)\k<x>/.test("kk<x>"), "lookbehind");
throws(() => new RegExp("[\\k](?<word>foo)"), SyntaxError);
function hot(rx, word, i) {
    if (i & 1) return rx.test(word);
    return rx.exec(word) !== null;
}
const rx = /^key:(\d+)$/;
for (let i = 0; i < 20000; ++i) {
    const w = "key:" + i;
    check(hot(rx, w, i), "hot");
    if (i % 4093 === 0) $262.gc();
    check(RegExp.lastMatch === w && RegExp.$1 === String(i), "hot state");
}
// The receiver and lastIndex are stable, but the subject is a new rope on
// every iteration. A match can keep it alive through RegExp.input and slices.
function use(rx, text) {
    rx.lastIndex = 1;
    return rx.test(text);
}
const prefix = "a".repeat(53);
const record = /a+(\d+)!/y;
for (let i = 0; i < 9000; i++) {
    const text = prefix + i + "!";
    check(use(record, text) && record.lastIndex === text.length, "sticky hit");
    if (i % 997 === 0) $262.gc();
    check(!use(record, prefix + i + ".") && record.lastIndex === 0, "sticky miss");
    check(RegExp.input === text && RegExp.$1 === String(i), "saved rope");
}
const realExec = RegExp.prototype.exec;
let calls = 0;
function exec(text) {
    check(this === record && text === "x", "custom receiver");
    calls++;
    return {};
}
RegExp.prototype.exec = exec;
check(use(record, "x") && calls === 1 && record.lastIndex === 1, "prototype assignment");
RegExp.prototype.exec = realExec;
record.exec = exec;
check(use(record, "x") && calls === 2, "own method");
delete record.exec;
let reads = 0;
Object.defineProperty(RegExp.prototype, "exec", {
    get() { reads++; return exec; },
    configurable: true
});
check(use(record, "x") && calls === 3 && reads === 1, "prototype getter");
Object.defineProperty(RegExp.prototype, "exec", {
    value: realExec, writable: true, configurable: true
});
check(use(record, prefix + "4!") && calls === 3, "restored method");
const pair = /(\u{1f600})(\d+)/uy;
for (let i = 0; i < 1000; i++) {
    const text = prefix + "\ud83d" + ("\ude00" + i);
    pair.lastIndex = prefix.length;
    const hit = pair.exec(text);
    check(hit.input === text && hit[1] === "😀" && hit[2] === String(i), "surrogate seam");
    check(hit.index === prefix.length && pair.lastIndex === text.length, "UTF-16 offsets");
}
print("regexp history ok");
