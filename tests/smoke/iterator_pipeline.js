// Why: Lazy iterators must keep their state alive across collections and release exhausted sources.
// What: Combine concat, zip, zipKeyed, chunks, windows, includes and join under forced collection.
// How: Mutate yielded snapshots and log observable next/return operations, including throwing cleanup.
// expect-args: --nursery=8
// expect-exit: 0
// expect-stdout: iterator pipeline ok
function check(ok, label) {
    if (!ok) throw new Error(label);
}
function collect() {
    $262.gc();
}
const log = [];
const later = {
    get [Symbol.iterator]() {
        log.push("method");
        return function () {
            log.push("open");
            collect();
            return [3, 4, 5].values();
        };
    }
};
const source = Iterator.concat([1, 2], later);
const groups = source.windows(2);
check(log.join() === "method", "opening too early");
const first = groups.next().value;
first[1] = 999;
collect();
check(groups.next().value.join() === "2,3", "shared window state");
check(log.join() === "method,open", "opening order");
check(groups.map(x => x.join("-")).join("|") === "3-4|4-5", "sliding");
check([NaN].values().includes(NaN), "SameValueZero");
check([1, 2, 3].values().chunks(2).join("|") === "1,2|3", "short chunk");
check([1].values().windows(0xffffffff, "allow-partial").next().value.join() === "1", "oversized window");

const id = Symbol("id");
const rows = Iterator.zipKeyed({[id]: [7], name: ["one", "two"], missing: undefined},
    {mode: "longest", padding: {[id]: {n: 8}}});
collect();
const row = rows.next().value;
check(Object.getPrototypeOf(row) === null && row[id] === 7 && !("missing" in row), "keyed row");
collect();
const padded = rows.next().value;
check(padded.name === "two" && padded[id].n === 8 && rows.next().done, "keyed padding");

function input(label, done) {
    return {
        next() {
            log.push(label);
            return {done, get value() { log.push("value"); return label; }};
        },
        return() {
            collect();
            log.push("close " + label);
            throw label;
        }
    };
}
log.length = 0;
const strict = Iterator.zip([input("a", true), input("b", false), input("c", false)], {mode: "strict"});
let mismatch;
try { strict.next(); } catch (e) { mismatch = e; }
check(mismatch instanceof TypeError && strict.next().done, "first error");
check(log.join() === "a,b,close c,close b", "strict trailing probe");

log.length = 0;
const early = Iterator.zip([input("left", false), input("right", false)]);
let closed;
try { early.return(); } catch (e) { closed = e; }
check(closed === "right" && log.join() === "close right,close left", "early close");
check(early.return().done && early.next().done, "double close");
print("iterator pipeline ok");
