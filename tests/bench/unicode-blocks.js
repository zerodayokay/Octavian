// Why: Text generators stage code points in ordinary arrays before encoding bounded batches.
// What: Emit 64 batches of non-BMP code points and validate the joined text.
// How: Reuse a staging array, verify the endpoints, and scan every Unicode scalar with a regexp.
const batches = 64;
const batchSize = 8192;
const first = 0x10000;
function emit() {
    const points = [];
    let text = "";
    for (let n = 0; n < batches; ++n) {
        const start = first + batchSize * n;
        for (let i = 0; i < batchSize; ++i) points[i] = start + i;
        text += String.fromCodePoint.apply(null, points);
        points.length = 0;
    }
    return text;
}
const out = emit();
const count = batchSize * batches;
if (out.length !== count * 2 || out.codePointAt(0) !== first ||
    out.codePointAt(out.length - 2) !== first + count - 1 || !/^\P{ASCII}+$/u.test(out)) {
    throw new Error("range");
}
print(out.length, out.codePointAt(out.length / 2));
