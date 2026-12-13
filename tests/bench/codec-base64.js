// Why: A binary payload often crosses a text-only transport in both directions.
// What: Alternate between allocating and in-place Base64 decoding of an offset view.
// How: Change the payload per round and verify all bytes and both guards at the end.
const payloadBytes = 131071;
const rounds = 48;
const input = new Uint8Array(payloadBytes + 2).subarray(1, payloadBytes + 1);
const output = new Uint8Array(payloadBytes + 2);
const dest = output.subarray(1, payloadBytes + 1);
const guard = 117;
output.fill(guard);
for (let i = 0; i < input.length; ++i) input[i] = (i * 37) ^ (i >>> 3);
const options = {alphabet: "base64url", omitPadding: true};
let check = 0;
for (let n = 0; n < rounds; ++n) {
    input[n] ^= n;
    const text = input.toBase64(options);
    const restored = n % 2 ? dest : Uint8Array.fromBase64(text, options);
    if (n % 2) {
        const result = dest.setFromBase64(text, options);
        if (result.read !== text.length || result.written !== payloadBytes) throw new Error("length");
    }
    if (restored.length !== payloadBytes || restored[n] !== input[n]) throw new Error("round trip");
    check = ((check * 31) + restored[n] + text.charCodeAt(n) + text.length) | 0;
}
if (output[0] !== guard || output[payloadBytes + 1] !== guard) throw new Error("offset");
for (let i = 0; i < input.length; ++i) if (input[i] !== dest[i]) throw new Error("content");
print(payloadBytes, rounds, check);
