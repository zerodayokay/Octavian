// Execute a real parser and printer, then check the whole result.
const input = "function subtotal( cents,qty){return cents*qty}";
const expected = "function subtotal(cents, qty) {\n  return cents * qty;\n}\n";
prettier.format(input, {
    parser: "babel",
    plugins: [prettierPlugins.babel, prettierPlugins.estree],
}).then(output => {
    if (output !== expected) throw new Error("formatting");
    print(prettier.version, JSON.stringify(output));
});
