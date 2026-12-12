// Why: Producers of dynamic expressions should not pin a code image per literal.
// What: Evaluate 16,384 distinct regexp literals, including a stateful flag.
// How: Retain the first one through a collection and check every source and flag.
const count = 16384;
let sum = 0;
let first;
for (var i = 0; i < count; ++i) {
    var source = "route-" + i;
    var re = eval("/" + source + "/g");
    if (re.source !== source || !re.global || re.lastIndex !== 0) throw new Error("wrong literal");
    if (i === 0) first = re;
    re.lastIndex = 1;
    sum += re.source.length;
}
$262.gc();
if (first.source !== "route-0" || first.lastIndex !== 1) throw new Error("lost first literal");
print(count, sum);
