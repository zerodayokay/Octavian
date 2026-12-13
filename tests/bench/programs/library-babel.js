// Compile typed source with two plugins and run the emitted function.
const source = "const subtotal = (cents: number, qty: number): number => cents * qty";
const output = Babel.transform(source, {
    filename: "cart.ts", plugins: ["transform-typescript", "transform-arrow-functions"]
}).code;
const result = new Function(output + ";return subtotal(425, 3);")();
if (result !== 1275 || output.includes("=>")) throw new Error("transform");
print(Babel.version, output, result);
