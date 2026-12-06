// L1's suite: a property read at one site from objects of one shape (IC hit, monomorphic).
var o = { x: 1, y: 2 }, s = 0;
for (var i = 0; i < 1000000; i++) s = (s + o.x + o.y) | 0;
print(s);
