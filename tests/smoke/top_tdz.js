// Smoke (L-361, debt tracker): reading a top-level let before its declaration throws a ReferenceError (TDZ).
// expect-exit: 0
// expect-stdout: true
try { print(z); } catch (e) { print(e instanceof ReferenceError); }
let z = 1;
