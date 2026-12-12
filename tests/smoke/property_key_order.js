// Why: A computed reference evaluates its key expression before the RHS,
// but ToPropertyKey is deferred until GetValue or PutValue.
// What: Distinguish plain writes, read-modify-write, null bases and throws.
// How: Record coercions and force a collection inside the key hook.
// expect-args: --nursery=8
// expect-exit: 0
// expect-stdout: property key order ok
function check(ok, label) {
    if (!ok) throw new Error(label);
}
let order = "";
const key = { [Symbol.toPrimitive]() { order += "c"; $262.gc(); return "x"; } };
function choose() { order += "k"; return key; }
function rhs() { order += "r"; return 5; }
const obj = {};
obj[choose()] = rhs();
check(order === "krc" && obj.x === 5, "plain " + order);
order = "";
obj[choose()] += rhs();
check(order === "kcr" && obj.x === 10, "compound " + order);
order = "";
const old = obj[choose()]++;
check(order === "kc" && old === 10 && obj.x === 11, "update");
for (const n of [null, undefined]) {
    order = "";
    let e;
    try { n[choose()] *= rhs(); } catch (err) { e = err; }
    check(e instanceof TypeError && order === "k", "null read " + order);
    order = "";
    e = undefined;
    try { n[choose()] = rhs(); } catch (err) { e = err; }
    check(e instanceof TypeError && order === "kr", "null write " + order);
}
let holder = { key };
order = "";
obj[holder.key] = (holder.key = "other", rhs());
check(order === "rc" && obj.x === 5 && !("other" in obj), "retained key");
print("property key order ok");
