// Parse a small module, then read the AST rather than timing library load alone.
const lines = Array.from({length: 128}, (_, i) =>
    "export const total" + i + " = cart?.items[" + i + "]?.price ?? 0;");
const source = lines.join("\n");
const program = acorn.parse(source, {sourceType: "module", ecmaVersion: 2022});
let sum = 0;
for (const node of program.body) {
    const expr = node.declaration.declarations[0].init;
    if (expr.operator !== "??" || expr.left.type !== "ChainExpression") throw new Error("AST");
    sum += expr.left.expression.object.property.value;
}
if (sum !== 8128 || program.end !== source.length) throw new Error("total");
print(acorn.version, program.body.length, sum);
