function warmKernel(iteration) {
    var name = "fn" + iteration;
    var term = iteration & 255;
    var source = "function " + name + "(x) { return (x + " + term + ") * 3; }";
    var ast = warmAcorn.parse(source, {ecmaVersion: 2022});
    var fn = ast.body[0];
    var expr = fn.body.body[0].argument;
    if (ast.end !== source.length || ast.body.length !== 1 || fn.id.name !== name ||
        expr.operator !== "*" || expr.right.value !== 3 ||
        expr.left.operator !== "+" || expr.left.right.value !== term) throw new Error("Acorn AST checksum");
    return term + ast.end;
}
