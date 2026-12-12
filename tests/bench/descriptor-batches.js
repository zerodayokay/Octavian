// Why: installing batches of descriptors should preserve values without
// repeatedly growing an intermediate JavaScript array.
// What: hydrate immutable records from a reusable field map.
// How: check enumerable flags and two reads from each new object.
const width = 96;
const rounds = 800;
const fields = {};
for (let i = 0; i < width; ++i) {
    fields["field" + i] = { value: i + 1, enumerable: true };
}
function hydrate() {
    let sum = 0;
    for (let i = 0; i < rounds; ++i) {
        const record = Object.defineProperties({}, fields);
        if (!record.propertyIsEnumerable("field0")) throw new Error("flags");
        sum += record.field0 + record.field95;
    }
    return sum;
}
const checksum = hydrate();
if (checksum !== rounds * (width + 1)) throw new Error("descriptor checksum");
print(checksum);
