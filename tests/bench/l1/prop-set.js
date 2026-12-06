// L1's suite: a store to an existing property at one site (IC store hit).
var o = { x: 0 };
for (var i = 0; i < 1000000; i++) o.x = i;
print(o.x);
