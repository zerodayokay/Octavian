// L1's suite: calls of a closure that reads and writes a captured binding.
function counter() { var n = 0; return function () { n++; return n; }; }
var c = counter(), s = 0;
for (var i = 0; i < 1000000; i++) s = c();
print(s);
