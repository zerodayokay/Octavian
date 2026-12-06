// L1's suite: small-integer arithmetic and comparison (Spectrum's int fast paths).
var s = 0;
for (var i = 0; i < 2000000; i++) s = (s + i * 3 - (i >> 1)) | 0;
print(s);
