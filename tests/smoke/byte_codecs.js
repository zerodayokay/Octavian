// Why: Codec fast paths must respect the view boundary and observable partial writes.
// What: Exercise the RFC 4648 alphabets, every byte, shared stores, invalid input and resize hooks.
// How: Check canonical strings and decode into sentinel-guarded destination slices.
// expect-exit: 0
// expect-stdout: byte codecs ok
function check(ok, label) {
    if (!ok) throw new Error(label);
}
function throws(fn, type, label) {
    try { fn(); } catch (e) { check(e instanceof type, label); return; }
    throw new Error(label + " accepted");
}
const vectors = ["", "Zg==", "Zm8=", "Zm9v", "Zm9vYg==", "Zm9vYmE=", "Zm9vYmFy"];
const word = new Uint8Array([102, 111, 111, 98, 97, 114]);
for (let n = 0; n < vectors.length; ++n) {
    const view = word.subarray(0, n);
    check(view.toBase64() === vectors[n], "padding");
    check(view.toBase64({omitPadding: true}) === vectors[n].replace(/=+$/, ""), "no padding");
    check(Uint8Array.fromBase64(vectors[n]).toHex() === view.toHex(), "decode");
}
const url = {alphabet: "base64url", omitPadding: true};
check(Uint8Array.fromHex("fBeFff").toBase64(url) === "--__", "url encode");
check(Uint8Array.fromBase64(" --\n_\t_ ", url).toHex() === "fbefff", "url decode");
throws(() => Uint8Array.fromBase64("--__"), SyntaxError, "url alphabet");
throws(() => Uint8Array.fromBase64("++//", url), SyntaxError, "standard alphabet");
throws(() => Uint8Array.fromBase64("Zh==", {lastChunkHandling: "strict"}), SyntaxError, "extra bits");
for (const buf of [new ArrayBuffer(258), new SharedArrayBuffer(258)]) {
    const bytes = new Uint8Array(buf);
    const view = new Uint8Array(buf, 1, 256);
    bytes.fill(85);
    let hex = "";
    for (let i = 0; i < view.length; ++i) hex += i.toString(16).padStart(2, "0");
    let r = view.setFromHex(hex.toUpperCase());
    check(r.read === hex.length && r.written === view.length && view.toHex() === hex, "all hex");
    const encoded = view.toBase64();
    view.fill(0);
    r = view.setFromBase64(encoded);
    check(r.read === encoded.length && r.written === view.length && view.toHex() === hex, "all base64");
    check(bytes[0] === 85 && bytes[257] === 85, "guard");
    view.fill(0);
    throws(() => view.setFromHex("fadeg0"), SyntaxError, "invalid hex");
    check(view[0] === 250 && view[1] === 222 && view[2] === 0, "partial hex");
    throws(() => view.setFromBase64("YWJj!"), SyntaxError, "invalid base64");
    check(view[0] === 97 && view[1] === 98 && view[2] === 99 && view[3] === 0, "partial base64");
    r = view.subarray(0, 3).setFromBase64("Zm9vYmFy");
    check(r.read === 4 && r.written === 3 && view[3] === 0, "bounded base64");
}
const rab = new ArrayBuffer(4, {maxByteLength: 8});
const tracked = new Uint8Array(rab, 1);
tracked.fill(102);
check(tracked.toBase64({get alphabet() { rab.resize(2); }}) === "Zg==", "re-witness");
throws(() => tracked.setFromBase64("Zg==", {get alphabet() { rab.transfer(); }}), TypeError, "detach");
let calls = 0;
const options = {get alphabet() { calls++; }};
throws(() => tracked.toBase64(options), TypeError, "detached read");
throws(() => tracked.setFromBase64("", options), TypeError, "detached write");
throws(() => Uint8Array.prototype.toBase64.call(new Int8Array(1), options), TypeError, "brand");
check(calls === 2, "brand before options, bounds after options");
const growing = new ArrayBuffer(3, {maxByteLength: 4});
const fixed = new Uint8Array(growing, 1, 2);
growing.resize(0);
check(fixed.toBase64({get alphabet() { growing.resize(3); }}) === "AAA=", "restored read");
growing.resize(0);
fixed.setFromBase64("Zm8=", {get alphabet() { growing.resize(3); }});
check(fixed.toHex() === "666f", "restored write");
// Cross the termination poll and SIMD boundaries with both clean and malformed suffixes.
const many = 4096;
const source = new Uint8Array(many * 3 + 1).fill(255);
const transport = source.toBase64(url);
check(transport === "_".repeat(many * 4) + "_w", "long url encode");
check(Uint8Array.fromBase64(transport, url).toHex() === "ff".repeat(source.length), "long url decode");
const target = new Uint8Array(many + 8).fill(41);
const before = "YWFh".repeat(many / 4);
throws(() => target.setFromBase64(before + "YQ!a"), SyntaxError, "invalid after complete blocks");
const prefix = many / 4 * 3;
check(target[prefix - 1] === 97 && target[prefix] === 41, "no extra bytes from base64 block");
const part = target.subarray(0, prefix).setFromBase64(before + "!");
check(part.read === many && part.written === prefix, "stopped before invalid input");
const spaced = target.setFromBase64(before + " \nYg==");
check(spaced.read === many + 6 && spaced.written === prefix + 1 && target[prefix] === 98, "skip whitespace");
throws(() => target.setFromHex("Ab".repeat(many) + "0g"), SyntaxError, "hex error after blocks");
check(target[many - 1] === 171 && target[many] === 41, "no extra hex bytes");
print("byte codecs ok");
