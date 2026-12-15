// the live JS JIT on BOTH Windows x64 (Win64) and Linux x64 (SysV). One route-handler-shaped workload
// (RegExp routing, JSON-like record transforms, capturing closures, BrandSlot native accessors, fast_ok host calls,
// string building, a TypedArray checksum, an OSR loop, exceptions with deopt, and moving-GC stress) must tier into
// Helios on either host: `helios_fns > 0 && helios_entries > 0`, results equal to their hand-computed values in
// every tier, and `VerifyHeap() == 0`. The measured TierStats are printed for the lane report (`--show-output`).

import oct_exec.runtime
import oct_heap.halo
import oct_heap.word
import oct_jit.rt

// Hand-computed results of the workload's pure functions (see the script's comments).
const Vx13ServeBatch: i32 = 818
const Vx13Checksum: i32 = 7200
const Vx13BrandStep: i32 = 216
const Vx13HostSum: i32 = 20
const Vx13OsrSum: i32 = 1_500_000
const Vx13HotRounds: i32 = 50
const Vx13StressRounds: i32 = 20
const Vx13Seed: u64 = 0xA613_0000_0000_0013

struct Vx13Ctx {
    checks: int
    failed: int
    first_fail: int
    helios_fns: int
    helios_entries: u64
    glint_fns: int
    glint_entries: u64
    osr_entries: u64
    rx_jit_runs: u64
    exit_calls: u32
    stress_gcs: u32
    heap_verify: int
}

Vx13Ctx.Check(mut self, ok: bool) {
    self.checks += 1
    if !ok {
        self.failed += 1
        if self.first_fail == 0 {
            self.first_fail = self.checks
        }
    }
}

struct Vx13State {
    a: &Arena
    entered: bool
    census_blocks: u64
    ctx: Vx13Ctx
}

const Vx13Defs: str = """
    // Request routing: digits after /api/users/ select the id, anything else is -1.
    var routeRe = /^\\/api\\/users\\/(\\d+)$/;
    function parseId(path) {
        var m = routeRe.exec(path);
        if (m === null) { return -1; }
        return m[1] | 0;
    }
    // A capturing handler (CreateClosure, LdCell/StCell): body "v1:<id>:user<i>" is 12 chars, or 11 for id -1.
    function makeHandler(prefix, scale) {
        let hits = 0;
        return function (req) {
            hits = (hits + 1) | 0;
            var id = parseId(req.path);
            var body = prefix + ":" + id + ":" + req.name;
            var rec = { id: id, score: (req.score * scale) | 0, len: body.length };
            return (rec.id + rec.score + rec.len) | 0;
        };
    }
    var reqs = [];
    for (var i = 0; i < 8; i++) {
        var path = (i % 4 === 3) ? "/api/other/" + i : "/api/users/" + (100 + i);
        reqs.push({ path: path, name: "user" + i, score: i + 1 });
    }
    var handler = makeHandler("v1", 3);
    // sum over i of id + 3 * (i + 1) + len = 115 + 119 + 123 + 22 + 131 + 135 + 139 + 34 = 818.
    function serveBatch(h, list) {
        var acc = 0;
        for (var i = 0; i < list.length; i++) {
            acc = (acc + h(list[i])) | 0;
        }
        return acc;
    }
    // sum over i < 64 of (7 * i) & 255 = 14112 - 27 * 256 = 7200.
    var buf = new Uint8Array(64);
    for (var i = 0; i < 64; i++) { buf[i] = (i * 7) & 255; }
    function checksum(a) {
        var s = 0;
        for (var i = 0; i < a.length; i++) { s = (s + a[i]) | 0; }
        return s;
    }
    // BrandSlot accessors with tag 5: sum over i in 1..16 of i + 5 = 216.
    function brandStep(x) {
        x.count = 0;
        var acc = 0;
        for (var i = 0; i < 16; i++) {
            x.count = (x.count + 1) | 0;
            acc = (acc + x.count + x.tag) | 0;
        }
        return acc;
    }
    // fast_ok host call: 10 additions of 2.
    function hostSum(n) {
        var s = 0;
        for (var i = 0; i < n; i++) { s = vx13FastAdd(s, 2); }
        return s;
    }
    function guarded(req) {
        if (req.score < 0) { throw new RangeError("bad score"); }
        return (req.score * 2) | 0;
    }
    // One long loop entered once: 12500 cycles of 0 + 1 + ... + 15 = 1500000.
    function osrSum(n) {
        var s = 0;
        for (var i = 0; i < n; i++) { s = (s + (i & 15)) | 0; }
        return s;
    }
"""

const Vx13Warm: str = """
    var okReq = { path: "/api/users/7", name: "user7", score: 4 };
    for (var k = 0; k < 3000; k++) {
        serveBatch(handler, reqs);
        checksum(buf);
        brandStep(bInst);
        hostSum(10);
        guarded(okReq);
    }
"""

const Vx13Hot: str = """
    var hot = [0, 0, 0, 0];
    for (var k = 0; k < 50; k++) {
        hot[0] = (hot[0] + serveBatch(handler, reqs)) | 0;
        hot[1] = (hot[1] + checksum(buf)) | 0;
        hot[2] = (hot[2] + brandStep(bInst)) | 0;
        hot[3] = (hot[3] + hostSum(10)) | 0;
    }
    hot;
"""

// Five negative scores throw RangeError; scores 0..4 add 0 + 2 + 4 + 6 + 8 = 20; a double score deopts to 5.
const Vx13Exceptions: str = """
    var errs = 0;
    var dsum = 0;
    for (var k = 0; k < 10; k++) {
        try {
            dsum = dsum + guarded({ path: "/", name: "x", score: k - 5 });
        } catch (e) {
            if (e instanceof RangeError) { errs++; }
        }
    }
    errs * 1000 + dsum * 10 + guarded({ path: "/", name: "d", score: 2.5 });
"""

const Vx13Stress: str = """
    var st = 0;
    for (var k = 0; k < 20; k++) {
        st = (st + serveBatch(handler, reqs)) | 0;
        st = (st + brandStep(bInst) + checksum(buf)) | 0;
    }
    st;
"""

Vx13Eval(w: mut Inside, ctx: mut Vx13Ctx, name: str, src: str): ?word.Value {
    v := w.Eval(name, src) else {
        ctx.Check(false)
        return none
    }
    if w.TakeException() != word.Undefined {
        ctx.Check(false)
        return none
    }
    return some(v)
}

Vx13Int(w: mut Inside, ctx: mut Vx13Ctx, name: str, src: str, want: i32) {
    v := Vx13Eval(w, ctx, name, src) else { return }
    ctx.Check(v == word.BoxInt32(want))
}

Vx13Stats(w: mut Inside, ctx: mut Vx13Ctx): ?rt.LiveTierStats {
    ts := w.TierStats() else {
        ctx.Check(false)
        return none
    }
    return some(ts)
}

// Registers the BrandSlot classes, publishes `bInst` (count 1, tag 5), and returns false on any failure.
Vx13Brand(w: mut Inside): bool {
    batch: [1]NativeClassDesc = [
        NativeClassDesc(
            name: "Vx13Base",
            parent_name: "",
            member_count: 2,
            weak_slot_mask: 0,
            has_external: false,
            brand_slots: W1b2BaseSlots,
            methods: EmptyNativeClassMethods,
            ctor: none,
            trace: none,
        ),
    ]
    ids := w.RegisterNativeClasses(w.a, &batch) else { return false }
    if ids.Len() != 1 {
        return false
    }
    w.SealNativeClassHierarchy()
    inst := w.AllocOldNativeInstance(ids.Items()[0], 0) else { return false }
    if !w.NativeSetSlot(inst, 0, word.BoxInt32(1)) || !w.NativeSetSlot(inst, 1, word.BoxInt32(5)) {
        return false
    }
    w.SetGlobal("bInst", inst) else { return false }
    return true
}

Vx13Body(w: mut Inside, ctx: mut Vx13Ctx) {
    ctx.Check(Vx13Brand(w))
    _ = Vx13Eval(w, ctx, "vx13_defs.js", Vx13Defs) else { return }
    // The first calls run before any tier-up: they pin the expected values in Ray.
    Vx13Int(w, ctx, "vx13_cold_serve.js", "serveBatch(handler, reqs);", Vx13ServeBatch)
    Vx13Int(w, ctx, "vx13_cold_sum.js", "checksum(buf);", Vx13Checksum)
    Vx13Int(w, ctx, "vx13_cold_brand.js", "brandStep(bInst);", Vx13BrandStep)
    Vx13Int(w, ctx, "vx13_cold_host.js", "hostSum(10);", Vx13HostSum)

    _ = Vx13Eval(w, ctx, "vx13_warm.js", Vx13Warm) else { return }
    ts0 := Vx13Stats(w, ctx) else { return }
    ctx.Check(ts0.helios_fns > 0)

    hot := Vx13Eval(w, ctx, "vx13_hot.js", Vx13Hot) else { return }
    _ = hot
    Vx13Int(w, ctx, "vx13_hot0.js", "hot[0];", Vx13HotRounds * Vx13ServeBatch)
    Vx13Int(w, ctx, "vx13_hot1.js", "hot[1];", Vx13HotRounds * Vx13Checksum)
    Vx13Int(w, ctx, "vx13_hot2.js", "hot[2];", Vx13HotRounds * Vx13BrandStep)
    Vx13Int(w, ctx, "vx13_hot3.js", "hot[3];", Vx13HotRounds * Vx13HostSum)
    ts1 := Vx13Stats(w, ctx) else { return }
    ctx.Check(ts1.helios_entries > ts0.helios_entries)

    Vx13Int(w, ctx, "vx13_osr.js", "osrSum(200000);", Vx13OsrSum)
    ts2 := Vx13Stats(w, ctx) else { return }
    Vx13Int(w, ctx, "vx13_exc.js", Vx13Exceptions, 5 * 1000 + 20 * 10 + 5)
    // The throws and the double score leave the warmed Helios `guarded` through its exits.
    ts3 := Vx13Stats(w, ctx) else { return }
    ctx.Check(ts3.exit_calls > ts2.exit_calls)

    saved := w.env.s.agent_cx.stress
    gcs0 := w.CollectionCount()
    SetTestStress(w, halo.StressGcEveryN | halo.StressEvacuateAll | halo.StressVerifyHeap)
    v_stress := Vx13Eval(w, ctx, "vx13_stress.js", Vx13Stress)
    SetTestStress(w, saved)
    if v := v_stress {
        ctx.Check(v == word.BoxInt32(Vx13StressRounds * (Vx13ServeBatch + Vx13BrandStep + Vx13Checksum)))
    }
    // The stress phase really collected (and moved) the nursery under the live JIT frames, and the heap held.
    ctx.stress_gcs = w.CollectionCount() -% gcs0
    ctx.Check(ctx.stress_gcs > 0 && !w.HeapLost())
    // The routes still resolve after the stress phase.
    Vx13Int(w, ctx, "vx13_after.js", "serveBatch(handler, reqs);", Vx13ServeBatch)

    ts := Vx13Stats(w, ctx) else { return }
    ctx.helios_fns = ts.helios_fns
    ctx.helios_entries = ts.helios_entries
    ctx.glint_fns = ts.glint_fns
    ctx.glint_entries = ts.glint_entries
    ctx.osr_entries = ts.osr_entries
    ctx.rx_jit_runs = ts.rx_jit_runs
    ctx.exit_calls = ts.exit_calls
    ctx.heap_verify = int(w.VerifyHeap() else { 1 })
    ctx.Check(ctx.heap_verify == 0)
}

Vx13EngineBody(e: mut Engine, sc: &Scope, st: mut Vx13State) {
    _ = sc
    var cl := e.NewCluster(st.a, ClusterOptions.Default()) else { return }
    add_desc := MakeSyncHostFnDesc("vx13FastAdd", 2, false, false, false, true)
    add_guards := W1b2HostArgNum | (W1b2HostArgNum << runtime.HostFastArgGuardBits)
    st.ctx.Check(cl.RegisterHostFunction(MakeSyncHostFnBindingFast(add_desc, W1b2FastAddSlow, some(W1b2FastAddFast),
        add_guards)))
    census := cl.Enter(&*e, st.a, some(Vx13Seed), mut st.ctx, Vx13Body) else {
        cl.Close(e)
        return
    }
    st.census_blocks = census.leaked_blocks
    st.entered = true
    cl.Close(e)
}

test "route-handler workload tiers into live Helios on Windows x64 and Linux x64 with Ray parity and HV1" (sys: &System) {
    if !rt.IsJsJitSupported() {
        return
    }
    var st := Vx13State(
        a: sys.arena,
        entered: false,
        census_blocks: 0,
        ctx: Vx13Ctx(
            checks: 0,
            failed: 0,
            first_fail: 0,
            helios_fns: 0,
            helios_entries: 0,
            glint_fns: 0,
            glint_entries: 0,
            osr_entries: 0,
            rx_jit_runs: 0,
            exit_calls: 0,
            stress_gcs: 0,
            heap_verify: -1,
        ),
    )
    var opts := Options.Default()
    opts.checks.stress = halo.StressVerifyHeap
    RunWithHeap[mut Vx13State](sys.arena, sys.heap, sys.io, opts, mut st, Vx13EngineBody) else {
        Assert(false)
        return
    }
    c := &st.ctx
    sys.Print("TierStats ({os}): helios_fns={hf} helios_entries={he} glint_fns={gf} glint_entries={ge}\n", (
        os: if Target.os == Os.Windows { "windows-x64" } else if Target.os == Os.Macos { "macos-arm64" } else { "linux-x64" },
        hf: c.helios_fns,
        he: c.helios_entries,
        gf: c.glint_fns,
        ge: c.glint_entries,
    )) else {}
    sys.Print("TierStats: osr_entries={oe} rx_jit_runs={rx} exit_calls={ex} stress_gcs={gc}\n", (
        oe: c.osr_entries,
        rx: c.rx_jit_runs,
        ex: c.exit_calls,
        gc: c.stress_gcs,
    )) else {}
    sys.Print("checks={n} failed={f} first_fail={ff} verify_heap={hv}\n", (
        n: c.checks,
        f: c.failed,
        ff: c.first_fail,
        hv: c.heap_verify,
    )) else {}
    Assert(st.entered && st.census_blocks == 0)
    Assert(c.checks > 0 && c.failed == 0)
    if Target.arch == Arch.X64 {
        Assert(c.helios_fns > 0 && c.helios_entries > 0)
        Assert(c.osr_entries > 0 && c.rx_jit_runs > 0)
    }
    Assert(c.exit_calls > 0 && c.stress_gcs > 0 && c.heap_verify == 0)
}
