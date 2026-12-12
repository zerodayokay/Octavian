// Why: Global escape algorithms differ for reserved bytes and surrogate halves.
// What: Check URI syntax, error handling, coercions, Annex B and UTF-16 construction.
// How: Cross stack, scratch and rope boundaries under a small nursery.
// expect-args: --nursery=8
// expect-exit: 0
// expect-stdout: uri strings ok
function eq(actual, expected) {
    if (actual !== expected) throw new Error(String(actual) + " != " + String(expected));
}
function malformed(fn, text) {
    try { fn(text); } catch (error) {
        if (error instanceof URIError) return;
        throw error;
    }
    throw new Error("missing URIError");
}
const smile = "\ud83d\ude00";
const lone = "\udfff\ud800";
for (const size of [0, 13, 63, 64, 65, 255, 1023, 4096]) {
    const prefix = "a".repeat(size);
    const text = prefix + " !?+/:%\u0000é" + smile;
    const encoded = prefix + "%20!?+/:%25%00%C3%A9%F0%9F%98%80";
    const component = prefix + "%20!%3F%2B%2F%3A%25%00%C3%A9%F0%9F%98%80";
    eq(encodeURI(text), encoded);
    eq(encodeURIComponent(text), component);
    eq(decodeURI(encoded), text);
    eq(decodeURIComponent(component), text);
    eq(decodeURI(prefix + "%2f%3F%23%5b"), prefix + "%2f%3F%23[");
    eq(decodeURIComponent(prefix + lone), prefix + lone);
    malformed(encodeURI, prefix + lone);
    for (const bad of ["%", "%0", "%80", "%af", "%g0", "%c0%80", "%e0%9f%bf",
                       "%ed%A0%80", "%f4%90%80%80", "%f5%80%80%80", "%F0%9F%98", "%C2%41"]) {
        malformed(decodeURIComponent, prefix + bad);
    }
    const legacy = prefix + "%20%21%3F+/%3A%25%00%E9%uD83D%uDE00%uDFFF%uD800";
    eq(escape(text + lone), legacy);
    eq(unescape(legacy), text + lone);
    eq(unescape(prefix + "\ud83d%uDE00%uD83d\ude00"), prefix + smile + smile);
}
eq(escape("aZ09_@*+-./~"), "aZ09_@*+-./%7E");
eq(unescape("%U0041%u%41%F%2g%00"), "%U0041%uA%F%2g\u0000");
eq(String.fromCharCode(-1, 65538), "\uffff\u0002");
eq(String.fromCharCode(0xd83d, 0xde00), smile);
eq(String.fromCharCode(0xdfff, 0xd800), lone);
let count = 0;
eq(String.fromCharCode({valueOf() { ++count; return 65; }}, 66.2), "AB");
eq(unescape({toString() { ++count; return "%41"; }}), "A");
eq(count, 2);
print("uri strings ok");
