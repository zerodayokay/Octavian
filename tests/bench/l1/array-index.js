// L1's suite: array element reads and writes and push (elements fast paths).
var a = [];
for (var i = 0; i < 1000; i++) a.push(i);
var s = 0;
for (var r = 0; r < 1000; r++) for (var j = 0; j < 1000; j++) { a[j] = a[j] + 1; s = (s + a[j]) | 0; }
print(s);
