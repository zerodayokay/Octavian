// Why: Streaming decoders often shift a partial record and refill an unaligned byte window.
// What: Slide a 256 KiB window 32 times with a 3-byte overlap offset.
// How: Keep all buffers live and checksum the moved data and the guard bytes.
const size = 256 * 1024;
const source = new Uint8Array(size + 1);
const bytes = new Uint8Array(size + 7);
for (let i = 0; i < source.length; i++) source[i] = i % 251;
const windowBytes = source.subarray(1);
let checksum = 0;
for (let pass = 0; pass < 32; pass++) {
    bytes.set(windowBytes, 2);
    bytes.copyWithin(5, 2, size + 2);
    bytes.copyWithin(0, 5, size + 5);
    checksum += bytes[pass] + bytes[size - 1] + bytes[size + 5];
}
for (let i = 0; i < size; i++) {
    if (bytes[i] !== source[i + 1]) throw new Error("bad window");
}
print(checksum);
