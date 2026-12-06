// L1's suite: allocation of small objects (the allocation path and the collector).
var keep = null;
for (var i = 0; i < 1000000; i++) keep = { x: i, y: keep === null ? 0 : 1 };
print(keep.x);
