// L1's suite: string concatenation and length (string paths).
var t = "", n = 0;
for (var i = 0; i < 200000; i++) { t += "ab"; if (t.length > 1000) { n += t.length; t = ""; } }
print(n);
