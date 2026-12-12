// Parse a batch of reducer declarations and ask for tokens and source ranges.
const lines = Array.from({length: 128}, (_, i) =>
    "let sum" + i + " = [" + i + ",4,9].reduce((a,b) => a+b,0);");
const source = lines.join("\n");
const program = esprima.parseScript(source, {tokens: true, range: true});
let sum = 0;
for (const node of program.body) {
    const call = node.declarations[0].init;
    if (call.arguments[0].type !== "ArrowFunctionExpression") throw new Error("reducer");
    sum += call.callee.object.elements[0].value;
}
if (sum !== 8128 || program.range[1] !== source.length) throw new Error("range");
print(esprima.version, program.tokens.length, sum);
