// Compile an in-memory TypeScript file to ES5 and run the emitted function.
const source = "const subtotal = (cents: number, qty: number): number => cents * qty";
const output = ts.transpileModule(source, {compilerOptions: {target: ts.ScriptTarget.ES5}}).outputText;
const result = new Function(output + ";return subtotal(425, 3);")();
if (result !== 1275 || output.includes("=>")) throw new Error("transpile");
print(ts.version, output, result);
