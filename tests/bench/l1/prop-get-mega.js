// L1's suite: a property read at one site from objects of 32 shapes (megamorphic).
var os = [];
for (var k = 0; k < 32; k++) { var o = {}; o["p" + k] = k; o.x = k; os.push(o); }
var s = 0;
for (var i = 0; i < 1000000; i++) s = (s + os[i & 31].x) | 0;
print(s);
