// Downstream `gen octavian.Bind` & `gen octavian.Class` E2E tests for Octavian Wave 1B.2.
// Verifies `&octavian.Heap` combined with `str`, `[]u8`, and `SharedBytes` compiles cleanly with zero `E0501`.

import octavian
import std.atomic

Wave1b2HeapStrBytes(h: &octavian.Heap, s: str, buf: []u8): i32 {
    _ = h
    var sum: i32 = Cast[i32](s.Len())
    for b in buf {
        sum = sum +% Cast[i32](b)
    }
    return sum
}

gen octavian.Bind(Wave1b2HeapStrBytes)

Wave1b2HeapSharedBytes(h: &octavian.Heap, sb: octavian.SharedBytes): i32 {
    _ = h
    b0 := sb.LoadSeqCstU8(0) else { return -1 }
    b1 := sb.LoadSeqCstU8(1) else { return -2 }
    return Cast[i32](b0) +% Cast[i32](b1)
}

gen octavian.Bind(Wave1b2HeapSharedBytes)

Wave1b2HeapAllThree(h: &octavian.Heap, s: str, buf: []u8, sb: octavian.SharedBytes): i32 {
    _ = h
    var sum: i32 = Cast[i32](s.Len())
    for b in buf {
        sum = sum +% Cast[i32](b)
    }
    if b0 := sb.LoadU8(0) {
        sum = sum +% Cast[i32](b0)
    }
    return sum
}

gen octavian.Bind(Wave1b2HeapAllThree)

// ---- Downstream `gen octavian.Class` + `gen octavian.Bind` live Helios O2 test declarations ----

struct W1b2CounterNode {
    /// get: value
    /// set: value
    value: octavian.Member[i32]
    /// get: step
    /// set: step
    step: octavian.Member[i32]
}

gen octavian.Class(W1b2CounterNode)

W1b2GenFastMul(a: i32, b: i32): i32 {
    return a *% b
}

gen octavian.Bind(W1b2GenFastMul)

W1b2GenFastStrHash(s: str): i32 {
    var h: i32 = 0
    for b in s.AsBytes() {
        h = (h *% 31 +% Cast[i32](b))
    }
    return h
}

gen octavian.Bind(W1b2GenFastStrHash)

W1b2GenFastPairLen(a: str, b: str): i32 {
    return Cast[i32](a.Len()) +% Cast[i32](b.Len())
}

gen octavian.Bind(W1b2GenFastPairLen)

W1b2GenFastCheckedSub(a: i32, b: i32): octavian.HostThrow!i32 {
    if b < 0 {
        fail octavian.HostThrow(kind: octavian.ErrorKind.RangeError, msg: "negative sub")
    }
    return a -% b
}

gen octavian.Bind(W1b2GenFastCheckedSub)

struct W1b2Probe {
    ok: atomic.Atomic[u32]
    failed: atomic.Atomic[u32]
    leaked: atomic.Atomic[u64]
}

W1b2Probe.Check(&self, cond: bool) {
    if cond {
        _ = self.ok.FetchAdd(1, atomic.Relaxed)
    } else {
        _ = self.failed.FetchAdd(1, atomic.Relaxed)
    }
}

view struct W1b2Case {
    a: &Arena
    probe: &W1b2Probe
}

W1b2BindHeapBody(w: mut octavian.Inside, p_ref: mut &W1b2Probe) {
    p := *p_ref
    v := w.Eval("w1b2_bind.js", "const u8 = new Uint8Array([10, 20, 30]); const sab = new SharedArrayBuffer(4); const sv = new Uint8Array(sab); sv[0] = 7; sv[1] = 8; Wave1b2HeapStrBytes('hello', u8) + Wave1b2HeapSharedBytes(sab) * 1000 + Wave1b2HeapAllThree('ab', u8, sab) * 1000000;") else {
        p.Check(false)
        return
    }
    // 5 + 60 = 65; (7+8)*1000 = 15000; (2+60+7)*1000000 = 69000000 -> 69015065
    p.Check(v == octavian.SyncBoxI32(69015065))
    hv := w.VerifyHeap() else { 1 }
    p.Check(hv == 0)
}

W1b2BindHeapEngine(e: mut octavian.Engine, sc: &Scope, c: &W1b2Case into sc) {
    _ = sc
    var cl_opts := octavian.ClusterOptions.Default()
    cl_opts.shared_memory = true
    var cl := e.NewCluster(c.a, cl_opts) else {
        c.probe.Check(false)
        return
    }
    c.probe.Check(cl.RegisterHostFunction(Wave1b2HeapStrBytesBinding()))
    c.probe.Check(cl.RegisterHostFunction(Wave1b2HeapSharedBytesBinding()))
    c.probe.Check(cl.RegisterHostFunction(Wave1b2HeapAllThreeBinding()))
    var p := c.probe
    census := cl.Enter(&*e, c.a, some(13), mut p, W1b2BindHeapBody) else {
        c.probe.Check(false)
        cl.Close(e)
        return
    }
    c.probe.leaked.Store(census.leaked_blocks, atomic.Relaxed)
    cl.Close(e)
}

test "Wave 1B.2 D1: gen octavian.Bind combines &Heap with str, []u8, and SharedBytes without E0501" (sys: &System) {
    probe := W1b2Probe(
        ok: atomic.Atomic[u32].New(0),
        failed: atomic.Atomic[u32].New(0),
        leaked: atomic.Atomic[u64].New(99),
    )
    c := W1b2Case(a: sys.arena, probe: &probe)
    opts := octavian.Options.Default()
    octavian.Run[&W1b2Case](sys.arena, sys.io, opts, &c, W1b2BindHeapEngine) else {
        Assert(false)
        return
    }
    Assert(probe.failed.Load(atomic.Relaxed) == 0 && probe.ok.Load(atomic.Relaxed) > 0)
    Assert(probe.leaked.Load(atomic.Relaxed) == 0)
}

W1b2LiveHeliosBody(w: mut octavian.Inside, p_ref: mut &W1b2Probe) {
    p := *p_ref
    cid := w.RegisterNativeClass(W1b2CounterNodeClassDesc()) else {
        p.Check(false)
        return
    }
    w.SealNativeClassHierarchy()
    cn := w.AllocOldNativeInstance(cid, 0) else {
        p.Check(false)
        return
    }
    p.Check(w.NativeSetSlot(cn, 0, octavian.SyncBoxI32(0)))
    p.Check(w.NativeSetSlot(cn, 1, octavian.SyncBoxI32(3)))
    w.SetGlobal("cn", cn) else {
        p.Check(false)
        return
    }
    _ = w.Eval("w1b2_live_def.js", """
        function Box() {}
        Box.prototype.mul = W1b2GenFastMul;
        var box = new Box();

        function hotBrandLoop(x) {
            x.value = 0;
            var s = 0;
            for (var i = 0; i < 64; i++) {
                x.value = (x.value + x.step) | 0;
                s = (s + x.value) | 0;
            }
            return s;
        }
        function hotBindLoop(b, n) {
            var s = 0;
            for (var i = 0; i < n; i++) {
                var p1 = "ab" + (i & 1);
                var p2 = "ef" + (i & 1);
                s = (s + b.mul(i, 2) + W1b2GenFastStrHash("ok") + W1b2GenFastPairLen(p1, p2) + W1b2GenFastCheckedSub(10, 3)) | 0;
            }
            return s;
        }
        function hotChecked(a, b) {
            return W1b2GenFastCheckedSub(a, b);
        }
        for (var k = 0; k < 2500; k++) {
            if (k < 400) {
                hotBrandLoop(cn);
                hotBindLoop(box, 30);
            }
            hotChecked(10, 2);
        }
    """) else {
        p.Check(false)
        return
    }
    ts0 := w.TierStats() else {
        p.Check(false)
        return
    }
    slow0 := w.BrandSlotSlowCalls()
    hf0 := w.HostFastCalls()
    if Target.arch == Arch.X64 {
        p.Check(ts0.helios_entries > 0)
    }

    v := w.Eval("w1b2_live_steady.js", """
        var bSum = 0;
        for (var k = 0; k < 50; k++) {
            bSum = (bSum + hotBrandLoop(cn)) | 0;
        }
        var fSum = hotBindLoop(box, 200);
        var threw = 0;
        try { hotChecked(5, -1); } catch (e) { if (e instanceof RangeError) threw = 1; }
        // bSum: 50 * (3 * 64 * 65 / 2) = 50 * 6240 = 312000
        // "ok" hash: (111*31 + 107) = 3548; pairLen("ab0","ef0") = 6; checkedSub(10,3) = 7
        // each iter: 2*i + 3548 + 6 + 7 = 2*i + 3561
        // fSum: 2*(199*200/2) + 200*3561 = 39800 + 712200 = 752000
        (bSum === 312000 && fSum === 752000 && threw === 1) ? 1 : 0;
    """) else {
        p.Check(false)
        return
    }
    ts1 := w.TierStats() else {
        p.Check(false)
        return
    }
    p.Check(v == octavian.SyncBoxI32(1))
    if Target.arch == Arch.X64 {
        p.Check(ts1.helios_entries > ts0.helios_entries)
        // ZERO slow BrandSlot host calls in steady-state O2 AND direct zero-VmStack HostFastCalls >= 600!
        p.Check(w.BrandSlotSlowCalls() == slow0)
        p.Check(w.HostFastCalls() -% hf0 >= 600)
    }

    hv := w.VerifyHeap() else { 1 }
    p.Check(hv == 0)
}

W1b2LiveHeliosEngine(e: mut octavian.Engine, sc: &Scope, c: &W1b2Case into sc) {
    _ = sc
    var cl := e.NewCluster(c.a, octavian.ClusterOptions.Default()) else {
        c.probe.Check(false)
        return
    }
    c.probe.Check(cl.RegisterHostFunction(W1b2GenFastMulBinding()))
    c.probe.Check(cl.RegisterHostFunction(W1b2GenFastStrHashBinding()))
    c.probe.Check(cl.RegisterHostFunction(W1b2GenFastPairLenBinding()))
    c.probe.Check(cl.RegisterHostFunction(W1b2GenFastCheckedSubBinding()))
    var p := c.probe
    census := cl.Enter(&*e, c.a, some(29), mut p, W1b2LiveHeliosBody) else {
        c.probe.Check(false)
        cl.Close(e)
        return
    }
    c.probe.leaked.Store(census.leaked_blocks, atomic.Relaxed)
    cl.Close(e)
}

test "Wave 1B.2 D2+D3 downstream: gen octavian.Class BrandSlot + gen octavian.Bind fast_ok in live Helios O2" (sys: &System) {
    probe := W1b2Probe(
        ok: atomic.Atomic[u32].New(0),
        failed: atomic.Atomic[u32].New(0),
        leaked: atomic.Atomic[u64].New(99),
    )
    c := W1b2Case(a: sys.arena, probe: &probe)
    opts := octavian.Options.Default()
    octavian.Run[&W1b2Case](sys.arena, sys.io, opts, &c, W1b2LiveHeliosEngine) else {
        Assert(false)
        return
    }
    Assert(probe.failed.Load(atomic.Relaxed) == 0 && probe.ok.Load(atomic.Relaxed) > 0)
    Assert(probe.leaked.Load(atomic.Relaxed) == 0)
}
