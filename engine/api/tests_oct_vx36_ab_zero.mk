// a fresh `ArrayBuffer`'s data is zeroed by one checked bulk copy per 4 KiB chunk (`ZeroStoreWords`),
// not by one checked store per word. Every byte must still read 0 at every length around the chunk edges, including
// lengths that are not a multiple of the 4-byte word, after the same sizes were filled with 0xFF, dropped and
// collected (so the allocator hands back dirty memory), and through the embedder's `NewArrayBuffer` and
// `NewArrayBufferFromBytes` (whose copy must land intact over the zeroed store). The heap verifies (HV1) at the end.

import oct_heap.word

// `CollectGcKind`'s full collection.
const I36FullGc: u32 = 2

// Lengths the embedder allocates: inside one chunk, at the chunk edge plus one, and past two chunks with a partial
// last word.
const I36SmallLen: int = 4095
const I36EdgeLen: u64 = 4097
const I36LargeLen: int = 8195

// The byte the pattern takes at index `i` (`i * 31 & 0xFF`, as in the script).
const I36PatternStep: int = 31
const I36ByteMask: int = 0xFF

// Fills buffers of every edge length with 0xFF, then drops them.
const I36Dirty: str = """
(function () {
    const sizes = [1, 3, 4, 5, 4095, 4096, 4097, 8191, 8192, 8195, 65536, 524288, 524291];
    globalThis.__i36 = [];
    for (let r = 0; r < 4; r++) {
        for (const n of sizes) { const b = new ArrayBuffer(n); new Uint8Array(b).fill(255); globalThis.__i36.push(b); }
    }
    globalThis.__i36 = null;
    return 1;
})()
"""

// 0 when every byte of fresh buffers of every edge length (and of a zero-length one) reads 0; a failing size otherwise.
const I36Check: str = """
(function () {
    const sizes = [0, 1, 3, 4, 5, 4095, 4096, 4097, 8191, 8192, 8195, 65536, 524288, 524291];
    for (let r = 0; r < 4; r++) {
        for (const n of sizes) {
            const b = new ArrayBuffer(n);
            if (b.byteLength !== n) return -1 - n;
            const u = new Uint8Array(b);
            for (let i = 0; i < n; i++) { if (u[i] !== 0) return 1 + n; }
            u.fill(255);
        }
    }
    return 0;
})()
"""

// 0 when the embedder's buffers hold zeros (`__i36z`) and the pattern (`__i36p`, `__i36q`); a failing tag otherwise.
const I36CheckHost: str = """
(function () {
    const z = new Uint8Array(globalThis.__i36z);
    if (z.length !== 4097) return 1;
    for (let i = 0; i < z.length; i++) { if (z[i] !== 0) return 2; }
    for (const [b, n] of [[globalThis.__i36p, 4095], [globalThis.__i36q, 8195]]) {
        const u = new Uint8Array(b);
        if (u.length !== n) return 3;
        for (let i = 0; i < n; i++) { if (u[i] !== ((i * 31) & 255)) return 4; }
    }
    return 0;
})()
"""

I36Int(w: mut Inside, name: str, src: str): i32 {
    v := w.Eval(name, src) else { return -1 }
    return if word.IsInt32(v) { word.UnboxInt32(v) } else { -1 }
}

// Fills `out` with the pattern.
I36Pattern(out: mut []u8) {
    for i in 0..out.Len() {
        out[i] = Trunc[u8]((i * I36PatternStep) & I36ByteMask)
    }
}

// Allocates `data` as an embedder buffer and binds it to global `name`; false when either step fails.
I36HostBuffer(w: mut Inside, name: str, data: []u8): bool {
    b := w.NewArrayBufferFromBytes(data) else { return false }
    w.SetGlobal(name, b) else { return false }
    return true
}

I36Body(w: mut Inside, p: mut &Probe) {
    p.That(I36Int(w, "i36d.js", I36Dirty) == 1)
    w.CollectGcKind(I36FullGc)
    p.That(I36Int(w, "i36c.js", I36Check) == 0)
    w.CollectGcKind(I36FullGc)
    p.That(I36Int(w, "i36c2.js", I36Check) == 0)
    var small: [I36SmallLen]u8 = [0; I36SmallLen]
    var large: [I36LargeLen]u8 = [0; I36LargeLen]
    I36Pattern(mut small)
    I36Pattern(mut large)
    zb := w.NewArrayBuffer(I36EdgeLen) else {
        p.That(false)
        return
    }
    w.SetGlobal("__i36z", zb) else {
        p.That(false)
        return
    }
    p.That(I36HostBuffer(w, "__i36p", &small))
    p.That(I36HostBuffer(w, "__i36q", &large))
    p.That(I36Int(w, "i36h.js", I36CheckHost) == 0)
    hv := w.VerifyHeap() else { 1 }
    p.That(hv == 0)
}

test "a fresh ArrayBuffer reads all zeros at every chunk-edge length after dirty memory is reused" (sys: &System) {
    Assert(RunInside(sys, I36Body))
}
