// Why: A decoder may write part of a view before reaching a bad character.
// What: Compare the result or exception and every byte, including the guards.
// How: Insert a separator near a vector or block boundary. Vary the destination
// size independently so a full view sometimes ends before the separator.
function exercise(length, distance, url) {
    const input = new Uint8Array(length);
    for (let i = 0; i < input.length; ++i) input[i] = i * 217 + 17;
    const options = {alphabet: url ? "base64url" : "base64", omitPadding: length % 3 !== 2};
    const hex = input.toHex(), b64 = input.toBase64(options);
    let hash = 93;
    function add(text) {
        for (let j = 0; j < text.length; ++j) hash = (Math.imul(hash, 31) + text.charCodeAt(j)) | 0;
    }
    add(hex);
    add(b64);
    const at = (length < 80 ? 15 : length < 180 ? 64 : 4095) + distance;
    for (const capacity of [length + 3, length, length - 1, Math.min(15, length)]) {
        const storage = new Uint8Array(capacity + 4);
        const view = storage.subarray(2, capacity + 2);
        for (const [name, text] of [["Hex", hex], ["Hex", hex.toUpperCase()], ["Base64", b64]]) {
            for (const separator of ["", url ? "/" : "_", ":", "\r\n", "\t", "==", "é", "🪐"]) {
                storage.fill(85);
                const bytes = text.slice(0, at) + separator + text.slice(at);
                try {
                    const result = view["setFrom" + name](bytes, options);
                    add(result.read + "/" + result.written);
                } catch (error) {
                    add(error.name);
                }
                for (let i = 0; i < storage.length; ++i) hash = (Math.imul(hash, 31) + storage[i]) | 0;
            }
        }
        print(length, distance, url, capacity, hash);
    }
}
for (const n of [14, 16, 18, 21, 31, 32, 33, 49, 65, 66, 89, 128, 155, 4097, 7253]) {
    for (const url of [false, true]) {
        for (const distance of [-2, 0, 2]) exercise(n, distance, url);
    }
}
