// Smoke (L-361): JSON.stringify of nested values.
// expect-exit: 0
// expect-stdout: {"a":[1,"x",null],"b":true}
print(JSON.stringify({ a: [1, "x", null], b: true }));
