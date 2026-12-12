// Why: An indexed access site can see different buffers through the same shape.
// What: Mix offsets, lengths, backing kinds and coercions after warming a numeric view.
// How: Check the live result, neighbor bytes and whether a rejected store coerces exactly once.
// expect-args: --nursery=8
// expect-exit: 0
// expect-stdout: indexed views ok
function check(ok, what) {
    if (!ok) throw new Error(what);
}
function exercise(T) {
    const width = T.BYTES_PER_ELEMENT;
    const touch = Function("view", "i", "x", "view[i] = x; return view[i];");
    const buf = new ArrayBuffer(10 * width);
    const full = new T(buf);
    const a = new T(buf, width, 6);
    full.fill(55);
    for (let i = 0; i < 12000; ++i) {
        const x = i & 63;
        check(touch(a, i % 6, x) === x, T.name);
    }
    check(full[0] === 55 && full[7] === 55, "bounds");
    $262.gc();
    const smaller = new T(buf, width, 2);
    const saved = a[2];
    check(touch(smaller, 2, 9) === undefined && a[2] === saved, "view length");
    let calls = 0;
    const moved = {valueOf() { ++calls; buf.transfer(); return 17; }};
    check(touch(a, 0, moved) === undefined && calls === 1, "detach in coercion");
    check(touch(a, 0, 11) === undefined, "detached");
    const next = new T(new ArrayBuffer(8 * width), 3 * width);
    check(touch(next, 1, 37) === 37 && new T(next.buffer)[4] === 37, "offset");
    const rab = new ArrayBuffer(3 * width, {maxByteLength: 5 * width});
    const live = new T(rab, width);
    check(touch(live, 1, 7) === 7, "resizable");
    check(touch(live, 1, {valueOf() { ++calls; rab.resize(width); return 19; }}) === undefined, "shrink");
    check(touch(live, 2, {valueOf() { ++calls; rab.resize(5 * width); return 13; }}) === 13, "grow");
    check(calls === 3, "one conversion per store");
    const shared = new T(new SharedArrayBuffer(4 * width));
    check(touch(shared, 1, 42) === 42, "shared");
    check(touch([0], 0, "plain") === "plain", "ordinary array");
}
for (const T of [Int8Array, Uint8Array, Uint8ClampedArray, Int16Array, Uint16Array,
                 Int32Array, Uint32Array, Float16Array, Float32Array, Float64Array]) {
    exercise(T);
}
print("indexed views ok");
