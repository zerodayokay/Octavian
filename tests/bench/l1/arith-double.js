// L1's suite: double arithmetic (Spectrum's number fast paths).
var s = 0.5;
for (var i = 0; i < 1000000; i++) s = s * 1.0000001 + 0.25;
print(s > 0);
