// Why: A small live set must survive sustained allocation pressure.
// What: Keep strings and every thousandth object across 100,000 iterations.
// How: Use a fixed nursery and read the retained objects at the end.
// expect-args: --nursery=8
// expect-exit: 0
// expect-stdout: live:99999 7 x99999 450000 100 50000 x50000
function churn(n) {
    var keep = "live:" + (n - 1);
    var holder = { k: 7, s: "" };
    var kept = [];
    var sum = 0;
    for (var i = 0; i < n; i++) {
        var o = { v: i, s: "x" + i };
        holder.s = o.s;
        sum = sum + (i % 10);
        if (i % 1000 === 0) kept.push(o);
    }
    return keep + " " + holder.k + " " + holder.s + " " + sum + " " + kept.length + " " + kept[50].v + " " + kept[50].s;
}
print(churn(100000));
