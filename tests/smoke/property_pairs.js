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
