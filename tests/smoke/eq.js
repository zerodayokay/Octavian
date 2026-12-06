// Smoke (L-361): loose and strict equality.
// expect-exit: 0
// expect-stdout: true true true true false
print("" + (1 == 1) + " " + (1 == "1") + " " + (null == undefined) + " " + (0 === -0) + " " + (NaN == NaN));
