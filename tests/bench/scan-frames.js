// Why: A frame reader scans sliced network buffers for the next and last separator.
// What: Locate delimiters and reject frames containing a reserved byte.
// How: Reuse a non-zero-offset view, moving the terminator on each pass.
const frameBytes = 65536;
const storage = new Uint8Array(frameBytes + 2);
const body = storage.subarray(1, frameBytes + 1);
body.fill(65);
storage[0] = storage[frameBytes + 1] = 0;
let checksum = 0;
for (let frame = 0; frame < 32; ++frame) {
    const end = frameBytes - 1 - frame;
    body[end] = 10;
    const first = body.indexOf(10, frame);
    const last = body.lastIndexOf(0);
    if (body.includes(0) || first !== end || last !== -1) throw new Error("invalid frame");
    checksum = Math.imul(checksum ^ first, 31) | 0;
    body[end] = 65;
}
print(checksum);
