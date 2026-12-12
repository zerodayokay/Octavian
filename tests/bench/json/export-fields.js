// Why: Data exports can filter objects using a wide list of projected fields.
// What: Use a replacer array of 2048 string keys with aliases, omitted fields and duplicates.
// How: Hash every output byte so changes in field order, content or duplication are visible.
function exportFields(width) {
    const row = {};
    const keys = [];
    for (let i = 0; i < width; i++) {
        if (i % 5) row["field" + i] = i;
        keys.push("field" + (width - 1 - i));
    }
    keys.push(7, "7", "field1", new String("field2"));
    row[7] = "seven";
    let checksum = 0;
    for (let pass = 0; pass < 3; pass++) {
        const json = JSON.stringify(row, keys);
        for (let j = 0; j < json.length; j++) {
            checksum = (Math.imul(checksum, 31) + json.charCodeAt(j)) | 0;
        }
    }
    return checksum;
}
print(exportFields(2048));
