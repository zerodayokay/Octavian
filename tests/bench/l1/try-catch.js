// L1's suite: throwing and catching (the exception path).
var n = 0;
for (var i = 0; i < 100000; i++) { try { if (i & 1) throw new RangeError("r"); n++; } catch (e) { n += 2; } }
print(n);
