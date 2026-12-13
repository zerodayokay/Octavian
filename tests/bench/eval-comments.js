// Why: A comment changes the source text without creating any executable code.
// What: Parse 16,384 distinct empty scripts in the same context.
// How: Alternate line and block comments and verify each completion.
const count = 16384;
let sum = 0;
for (var i = 0; i < count; ++i) {
    const src = (i & 1) ? "// line " + i : "/* line " + i + " */;";
    if (eval(src) !== undefined) throw new Error("unexpected completion at " + i);
    sum += i;
}
print(count, sum);
