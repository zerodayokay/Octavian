// Why: a module with an unresolved import must never start executing.
// What: cycle identity, ambiguous exports, exact key order and link-before-evaluate.
// How: a diamond resolves the same live cell through two aliases. A separate
// import attempts to name a conflict after requesting a side-effect module.
// expect-args: --module --nursery=8
// expect-exit: 0
// expect-stdout: module linking ok
import * as barrel from "./fixtures/barrel.mjs";
import {shared, copy, shift, increment} from "./fixtures/barrel.mjs";
function check(ok, why) {
    if (!ok) throw new Error(why);
}
check(!("overlap" in barrel), "ambiguous star export");
check(Object.keys(barrel).join("/") === "10/2/copy/increment/shared/shift/\u{10000}/\uE000", "key order");
check(barrel[2] === 1 && barrel[10] === 2 && barrel["\u{10000}"] === 1 && barrel["\uE000"] === 2, "lookups");
$262.gc();
check(shared === 41 && copy === 41 && shift === 41, "initial values");
increment();
check(shared === 42 && copy === 42 && shift === 42 && barrel.copy === 42, "live re-exports");
import("./fixtures/invalid.mjs").then(() => { throw new Error("linked"); }, error => {
    check(error instanceof SyntaxError, "link error");
    check(!globalThis.startedTooSoon, "dependency evaluated before linking");
    print("module linking ok");
});
