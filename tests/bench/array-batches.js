// Why: Batch processors initialize, copy and update arrays before dispatch.
// What: Fill integer queues, widen a subrange and clone rows with references.
// How: Check first, middle and last entries, shifted starts and independent copies.
let hash = 0;
const count = 8192;
for (let n = 0; n < 48; ++n) {
    const batch = new Array(count).fill(n);
    batch.fill(n + 0.5, count / 4, count * 3 / 4);
    batch.shift();
    const copy = Array.from(batch);
    const marker = { index: n };
    const refs = new Array(count).fill(marker);
    const fork = Array.from(refs);
    fork[0] = null;
    copy[0] = -1;
    if (refs[0] !== marker || fork[count - 1] !== marker || batch[0] !== n ||
        copy.length !== count - 1 || copy[count / 2] !== n + 0.5 || copy[count - 2] !== n)
        throw new Error("invalid batch");
    for (let i = n; i < count - 1; i += 47) hash = Math.imul(hash ^ (copy[i] * 2), 31);
}
print(hash);
