// Why: Copying batches of index-keyed records should not atomize a decimal name per item.
// What: Object rest removes two metadata fields from an indexed record batch.
// How: Check the copied values, excluded keys and an accumulated checksum.
const width = 384;
const rounds = 600;
const batch = {id: 9, size: width, kind: "records"};
for (let i = 0; i < width; ++i) batch[i] = i + 1;
function run() {
    let total = 0;
    for (let i = 0; i < rounds; ++i) {
        const {id, size, ...payload} = batch;
        if (payload.kind !== batch.kind || "size" in payload || "id" in payload) throw new Error("metadata");
        const j = i % width;
        total += id + size + payload[j] + payload[width - 1 - j];
    }
    return total;
}
const sum = run();
if (sum !== rounds * (batch.id + width + width + 1)) throw new Error("checksum");
print(sum);
