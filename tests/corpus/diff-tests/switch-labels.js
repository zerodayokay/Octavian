// switch fall-through, labelled loops and labelled blocks (diff-tests seed).
function classify(n) {
  var out = "";
  switch (n % 5) {
    case 0: out += "zero";
    case 1: out += "one"; break;
    case 2: { let x = "two"; out += x; break; }
    default: out += "other";
    case 4: out += "four";
  }
  return out;
}
var r = [];
for (var i = 0; i < 7; i++) r.push(classify(i));
print(r.join(" "));

var found = [];
outer: for (var a = 0; a < 5; a++) {
  inner: for (var b = 0; b < 5; b++) {
    if (b > a) continue outer;
    if (a * b === 6) break outer;
    if ((a + b) % 2) continue inner;
    found.push(a + "" + b);
  }
}
print(found.join(","));

block: {
  print("in block");
  if (found.length > 2) break block;
  print("not reached");
}
var s = "x";
switch (s) {
  case "y": print("y"); break;
  case "x": print("x");
}
