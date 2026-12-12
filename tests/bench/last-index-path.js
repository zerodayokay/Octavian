// Why: Finding the parent segment of a URL should not enumerate all earlier separators.
// What: 100,000 bounded lastIndexOf calls on a deep ASCII path. Expected checksum 134164546.
// How: Vary the end position over 64 code units and accumulate the resulting offsets.

const source = "https://example.test/" + "items/product/series/".repeat(64) + "details.json";
let total = 0;
for (let pass = 0; pass < 100000; ++pass) {
    total += source.lastIndexOf("/", source.length - (pass & 63));
}
print(total);
