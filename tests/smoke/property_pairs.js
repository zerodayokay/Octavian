// Why: Paired field reads and signed-zero guards must preserve exit state.
// What: Four slot layouts, changing shapes, accessors and coercion effects.
// How: Warm ordinary reads, then replace each operand and check the result.
// expect-exit: 0
// expect-stdout: property pairs ok
function check(ok, why) { if (!ok) throw Error(why); }
const rows = [
    {x: 3, y: 11}, {y: 12, x: 4}, {a: 0, x: 5, y: 13}, {y: 14, b: 0, x: 6},
];
function area(row) { return row.x * row.y; }
function sum(xs) {
    let result = 0;
    for (let i = 0; i < 512; i++) {
        const row = xs[i & 3];
        result += row.x * row.y;
    }
    return result;
}
const normal = (33 + 48 + 65 + 84) * 128;
for (let i = 0; i < 30000; i++) {
    const index = i & 3;
    check(area(rows[index]) === (3 + index) * (11 + index), "field order");
    if ((i & 63) === 0) check(sum(rows) === normal, "sum");
}
// Each copy has a different low-bit phase. A chunk can start anywhere
// and the original loop must still run any leftover iterations.
function cycle(list, lo, end) {
    let sum = 0;
    for (let i = lo; i < end; ++i) {
        const row = list[3 & i];
        sum += row.x * row.y;
    }
    return sum;
}
function backwards(list, first, n) {
    let sum = 0;
    for (let i = first; i > n; i -= 3) sum += list[i & 3].x;
    return sum;
}
function replace(list, end) {
    let sum = 0;
    for (let i = 0; i < end; i++) {
        const row = list[i & 3];
        sum += row.x * row.y;
        if (i === 17) list[1] = {x: 1, y: 1};
    }
    return sum;
}
for (let run = 0; run < 128; ++run) {
    const lo = (run & 15) - 8, end = 2048 + run;
    let a = 0, b = 0;
    for (let i = lo; i < end; ++i) a += [33, 48, 65, 84][i & 3];
    for (let i = end; i > lo; i -= 3) b += (i & 3) + 3;
    check(cycle(rows, lo, end) === a, "chunk entry");
    check(backwards(rows, end, lo) === b, "negative step");
    check(replace(rows.slice(), 516) === normal + 230 - 124 * 47, "in-loop write");
}
check(cycle(rows, 1, 3) === 113 && cycle([], 0, 0) === 0, "short loop");
let reads = 0;
const moved = rows.slice();
moved[2] = {get x() { ++reads; return 5; }, y: 13};
check(cycle(moved, 2, 2061) === 514 * 230 + 65 + 84 + 33 && reads === 515, "guard exit");
check(cycle(moved, 0, 2) === 81 && reads === 515, "unvisited getter");
const first = rows[0];
first.x = 0;
first.y = -2;
check(Object.is(area(first), -0), "negative rhs");
check(sum(rows) === normal - 33 * 128, "zero sum");
first.x = -5;
first.y = 0;
check(Object.is(area(first), -0), "negative lhs");
first.x = 0;
check(Object.is(area(first), 0), "positive zero");
first.x = 2147483647;
first.y = -3;
check(area(first) === -6442450941, "overflow");
let log = "";
rows[0] = {
    get x() { log += "x"; return {valueOf() { log += "v"; return 7; }}; },
    get y() { log += "y"; return 6; },
};
check(sum(rows) === normal + 9 * 128 && log === "xyv".repeat(128), "accessor order");
rows[0] = {x: 3, y: 11};
delete rows[1].y;
check(Number.isNaN(sum(rows)), "missing field");
rows[1].y = 12;
check(sum(rows) === normal, "reinserted field");
print("property pairs ok");
