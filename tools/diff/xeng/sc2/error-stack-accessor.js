// SC2's vote on `error-stack-accessor` (design/10-scope.md SC2; 13-builtins.md;
// L-125; 17-testing.md 5): does the engine expose the Error Stack Accessor
// proposal's accessor, a getter and a setter on Error.prototype, with a
// string stack on a new Error? Prints one line: `error-stack-accessor
// exposed` or `error-stack-accessor absent`, then what it saw for the review.
var d = Object.getOwnPropertyDescriptor(Error.prototype, "stack");
var accessor = d !== undefined && typeof d.get === "function" && typeof d.set === "function";
var e = new Error("x");
var own = Object.getOwnPropertyDescriptor(e, "stack");
print("error-stack-accessor", accessor && typeof e.stack === "string" ? "exposed" : "absent");
print("prototype=" + (d === undefined ? "none" : accessor ? "accessor" : "other") + " own=" + (own === undefined ? "none" : typeof own.get === "function" ? "accessor" : "data") + " type=" + typeof e.stack);
