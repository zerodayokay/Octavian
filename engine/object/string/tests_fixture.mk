// Why: string tests share concise wrappers for running bodies over RunOnHeap and reading or comparing cell bytes.
// What: TestSecret, WithContext, WithHeap, ReadAll, HoldsBytes, and Outcome.
// How: creates an Arena on sys.heap, forwards to RunOnHeap, and traverses leaves to compare full string content.

import oct_base.hash

/// The cluster secret the tests hash with (HS1).
const TestSecret: hash.Secret = hash.Secret(k0: 0x0123_4567_89AB_CDEF, k1: 0xFEDC_BA98_7654_3210)

/// Runs `body` on a fresh one-agent heap (`RunOnHeap`) over an arena of the system heap, with no input and `ctx`.
WithContext[C](sys: &System, secret: hash.Secret, body: HeapBody[C], ctx: mut C): HeapError!void {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var no_input: [1]u8 = [0]
    try RunOnHeap(&a, no_input[0..0], secret, body, ctx)
}

/// Runs `body` as `WithContext` does with a fresh record of checks; true when it recorded some and every one held.
WithHeap(sys: &System, secret: hash.Secret, body: HeapBody[Checks]): HeapError!bool {
    var ck := Checks.New()
    try WithContext(sys, secret, body, mut ck)
    return ck.AllHeld()
}

/// Reads all of string `idx`'s bytes (flattening it) into `out`, returning how many there were; none when they do
/// not fit or the flat string has no span.
ReadAll(h: mut StrHeap, idx: u32, out: mut []u8): OutOfMemory!?int {
    flat := try h.Flatten(idx)
    cl := h.Cells()
    span := cl.SpanOf(flat) else {
        return none
    }
    k := Cast[int](span.len)
    if k > out.Len() {
        return none
    }
    cl.ReadBytes(span.idx, span.size, span.off, mut out[0..k])
    return some(k)
}

/// True when string `idx` holds exactly `want`.
HoldsBytes(h: mut StrHeap, idx: u32, want: []u8): OutOfMemory!bool {
    var buf: [4096]u8 = [0; 4096]
    read := try ReadAll(mut *h, idx, mut buf[0..4096])
    k := read else {
        return false
    }
    if k != want.Len() {
        return false
    }
    for i in 0..k {
        if buf[i] != want[i] {
            return false
        }
    }
    return true
}

/// What a string constructor returned: 0 for a string, 1 InvalidWtf8, 2 StringTooLong, 3 OutOfMemory.
Outcome(r: StrError!u32): int {
    match r {
        ok(_) {
            return 0
        }
        err(e) {
            match e {
                InvalidWtf8 {
                    return 1
                }
                StringTooLong {
                    return 2
                }
                _ {
                    return 3
                }
            }
        }
    }
}
