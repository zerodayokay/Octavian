// Smoke (L-394, L-367): 100,000 iterations of String and object churn; the live set, held in the function's registers
// and in the objects they name, reads back. By default octavian's moving nursery is off (L-394's interim, H3b Q2: strings
// take fresh blocks, objects are old); with --nursery=8, and in every octavian_check run, the nursery fills and collects by
// itself, and the same output must come back.
// The gate runs it with the moving nursery attached (L-418 (D8)).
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
