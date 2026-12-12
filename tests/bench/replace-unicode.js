// Why: Recalculating UTF-16 positions from the beginning for each match makes Unicode input expensive.
// What: Four delimiter replacements across 2,048 mixed-script rows. Expected checksum 74192.
// How: Replace ASCII delimiters alongside three-byte Georgian letters and four-byte emoji.

const source = "გზა🙂,42,".repeat(2048);
let total = 0;
for (let pass = 0; pass < 4; ++pass) {
    const line = source.replaceAll(",", ":");
    total += line.length + line.charCodeAt(5) + line.charCodeAt(line.length - 1);
}
print(total);
