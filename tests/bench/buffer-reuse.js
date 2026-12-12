// Why: Binary pipelines reinterpret the same staging area with different integer views.
// What: Write and move signed records into an overlapping unsigned view of a 1 MiB buffer.
// How: Vary the fill value, verify the signed conversion and check both boundaries.
const bytes = new ArrayBuffer(1024 * 1024);
const source = new Int32Array(bytes, 0, bytes.byteLength / 4 - 1);
const out = new Uint32Array(bytes, 4);
let checksum = 0;
for (let pass = 1; pass <= 32; pass++) {
    source.fill(-pass);
    source[0] = pass;
    out.set(source);
    if (out[0] !== pass || out[out.length - 1] !== (-pass >>> 0)) throw new Error("bad record");
    checksum += out[0] + (out[1] & 255);
}
print(checksum);
