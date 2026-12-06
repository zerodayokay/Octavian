// Smoke (L-361, Q-R3): 100,000 string concatenations finish (the agent's String heap grows by nursery blocks before L2).
// expect-exit: 0
// expect-stdout: 100000
var s = "";
for (var i = 0; i < 100000; i++) s += "x";
print(s.length);
