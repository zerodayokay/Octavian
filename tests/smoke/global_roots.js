// Why: A remembered global can change again before the next nursery collection.
// What: Alternate global var and lexical roots, change tags and retain old objects.
// How: Allocate across many blocks, then verify the last stores on each side of GC.
// expect-args: --nursery=8
// expect-exit: 0
// expect-stdout: global roots ok
var latest = null;
let other = null;
const held = [];
for (var round = 0; round < 6; ++round) {
    for (var j = 0; j < 5000; ++j) {
        latest = {index: j, tag: round};
        other = {index: j, last: latest};
        if ((j & 2047) === 0) held.push(other);
    }
    $262.gc();
    if (latest.index !== 4999 || latest.tag !== round ||
        other.index !== 4999 || other.last !== latest) throw new Error("live global lost");
    latest = 19;
    other = "round" + round;
    $262.gc();
    if (latest !== 19 || other !== "round" + round) throw new Error("replacement lost");
}
for (const record of held) {
    if (record.index !== record.last.index || (record.index & 2047) !== 0)
        throw new Error("retained global lost");
}
print("global roots ok");
