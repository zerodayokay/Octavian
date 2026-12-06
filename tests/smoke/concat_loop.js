// Smoke (L-361, debt tracker): 1,000 string concatenations (the agent's String heap must not run out before a collector).
// expect-exit: 0
// expect-stdout: 1000
var s = "";
for (var i = 0; i < 1000; i++) s += "x";
print(s.length);
