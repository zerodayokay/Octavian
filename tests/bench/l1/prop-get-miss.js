// L1's suite: a read of a property the object and its prototypes lack (IC miss path, undefined).
var o = { a: 1 }, n = 0;
for (var i = 0; i < 1000000; i++) if (o.b === undefined) n++;
print(n);
