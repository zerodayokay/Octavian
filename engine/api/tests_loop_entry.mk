// Why: An optimized loop can outlive a failed attempt to compile its enclosing function.
// What: Repeated calls should enter compiled code directly after warmup.
// How: Count transitions over 2048 calls and check the complete checksum against Ray and d8.

import oct_heap.word
import oct_jit.rt

const ViewLoop: str = """
const readings = [];
for (let i = 0; i < 512; ++i) readings.push(i - 256 + 0.25);
const view = new Int16Array(readings.length + 2);
function checksum(iteration) {
    const index = iteration & 511;
    readings[index] = (iteration & 16383) + 0.5;
    view.set(readings, 1);
    if (view[index + 1] !== (iteration & 16383) || view[0] || view[513])
        throw new Error("view");
    let check = 0;
    for (let j = 1; j <= 512; j += 3) check = (check * 33 ^ view[j]) | 0;
    return check;
}
function batches(n) {
    let hash = 0;
    for (let i = 0; i < n; ++i) hash = Math.imul(hash, 31) + checksum(i) | 0;
    return hash;
}
batches(2048);
"""

// The failure needed one OSR transition every two calls. Leave room for
// cold feedback, interrupts, inlining and differences between compilers.
const ViewLoopMaxOsr: u64 = 128
const ViewLoopHash: i32 = -1024048159

CheckLoopEntry(w: mut Inside, p: mut &Probe) {
    if !rt.IsJsJitSupported() {
        return
    }
    p.That(TierSetMode(&w.env, rt.TierMode.Default))
    result := w.Eval("readings.js", ViewLoop) else {
        p.That(false)
        return
    }
    p.That(result == word.BoxInt32(ViewLoopHash))
    st := w.TierStats() else {
        p.That(false)
        return
    }
    p.That(st.helios_entries > 0 && st.osr_entries < ViewLoopMaxOsr)
}

test "hot functions keep a callable entry when O2 accepts only their inner loop" (sys: &System) {
    if !rt.IsJsJitSupported() {
        return
    }
    Assert(RunInside(sys, CheckLoopEntry))
}
