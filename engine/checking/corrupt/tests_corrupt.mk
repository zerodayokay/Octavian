// Why: the cage corruptor, canary verification, and child runner must behave deterministically.
// What: unit tests for Layer, CorruptSentinel, ParseCorruptFlag, CorruptRng, CorruptCellField, VerifyCanary, VerifyTrustedHashes, and RunCorruptScript.
// How: exercises metadata parsers, deterministic PRNG injection, K1..K3 mutations, and child-process exit status on planted canary failure.

import oct_base.hash
import oct_heap.cage
import oct_heap.cx
import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.shape
import oct_object.string

const CorruptTestSecret: hash.Secret = hash.Secret(k0: 0x434F_5252_5550_5431, k1: 0x5358_3332_5445_5354)
const CorruptTestAgent: u32 = 1

test "corrupt layer witness, sentinel, class metadata, and --corrupt flag parser" {
    Assert(Layer() > 0)
    Assert(CorruptSentinel == "OCT_CHECKING_CORRUPT_L3_69")
    Assert(AllClasses.Len() == 7)
    for c in AllClasses {
        name := ClassName(c)
        Assert(ParseCorruptClass(name).Must() == c)
        Assert(RuleTested(c).Len() >= 2)
    }

    cfg := ParseCorruptFlag("K1,100", 42).Must()
    Assert(cfg.class == CorruptClass.K1 && cfg.rate == 100 && cfg.seed == 42)
    cfg2 := ParseCorruptFlag("k7,0", 9).Must()
    Assert(cfg2.class == CorruptClass.K7 && cfg2.rate == 0)

    for bad in ["", "K1", "K8,10", "K1,-1", "K1,abc", "K1,10,20", "K1,", ",10", "K1,1000001"] {
        Assert(ParseCorruptFlag(bad, 1).IsNone())
    }
}

test "corrupt PRNG determinism, rate injection, canary checks, and trusted hash checks" (sys: &System) {
    var r1 := CorruptRng.New(12345)
    var r2 := CorruptRng.New(12345)
    for _ in 0..32 {
        Assert(r1.NextU64() == r2.NextU64())
    }

    var r_off := CorruptRng.New(7)
    var r_always := CorruptRng.New(7)
    for _ in 0..20 {
        Assert(!r_off.ShouldInject(0))
        Assert(r_always.ShouldInject(1))
    }

    // Canary fill & tampering detection.
    buf := sys.arena.Slice[u8](4096).Must()
    FillCanary(buf, 0xCAFE_BABE)
    Assert(VerifyCanary(buf[..], 0xCAFE_BABE).IsNone())
    buf[777] = buf[777] ^ 0xFF
    Assert(VerifyCanary(buf[..], 0xCAFE_BABE).Must() == 777)

    // Trusted region hash comparison detects unauthorized mutations.
    t0 := b"shape-table-entry-0"
    t1 := b"code-table-entry-1"
    t1_mut := b"code-table-entry-X"
    before: [2]u64 = [HashTrustedBytes(CorruptTestSecret, t0), HashTrustedBytes(CorruptTestSecret, t1)]
    after_clean: [2]u64 = [HashTrustedBytes(CorruptTestSecret, t0), HashTrustedBytes(CorruptTestSecret, t1)]
    after_dirty: [2]u64 = [HashTrustedBytes(CorruptTestSecret, t0), HashTrustedBytes(CorruptTestSecret, t1_mut)]
    allow_none: [2]bool = [false, false]
    allow_one: [2]bool = [false, true]
    Assert(VerifyTrustedHashes(before[..], after_clean[..], allow_none[..]).IsNone())
    Assert(VerifyTrustedHashes(before[..], after_dirty[..], allow_none[..]).Must() == 1)
    Assert(VerifyTrustedHashes(before[..], after_dirty[..], allow_one[..]).IsNone())
}

struct CorruptHeapState {
    ck: string.Checks
}

CorruptHeapBody(input: []u8, a: &Arena, s: mut string.StrHeap, henv: &string.HeapEnv, st: mut CorruptHeapState): string.HeapError!void {
    _ = input
    var ss_store := trusted.ClusterTrustedAlloc.New(henv.pool, trusted.UnlimitedTrustedBytes)
    defer {
        _ = ss_store.Release()
    }
    var ss := try shape.ShapeSpace.New(henv.pool, &ss_store, 4096, 64, cx.NoChecksHooks)
    defer {
        _ = ss.Release()
    }
    s.agent_cx.agent_id = CorruptTestAgent
    sid := try ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceOrdinary, 0, 2, 0, 0, 0))
    rec := ss.GetShape(sid)
    var h := elements.ObjectHeap.New(
        s.c,
        s.tbl,
        henv.pool,
        mut *s.bt,
        mut *s.chunks,
        mut *s.old,
        mut *s.nursery,
        mut *s.large,
        mut *s.bctx,
        mut *s.agent_cx,
        CorruptTestSecret,
    )
    obj := try closure.NewObjectCell(mut h, sid, &rec, elements.KindPackedInt32, closure.NoSlots[..])
    cell_size := cell.ObjectCellSize(u32(rec.internal_words), u32(rec.inline_cap))

    var log := CorruptLog.New(a)
    var rng := CorruptRng.New(99)

    // Invalid target or misaligned/disallowed offset is rejected safely (G1).
    st.ck.That(!CorruptCellField(mut h, mut log, mut rng, CorruptClass.K2, 0, cell_size, cage.OffShapeId, 4, 1))
    st.ck.That(!CorruptCellField(mut h, mut log, mut rng, CorruptClass.K2, obj.idx, cell_size, cage.ObjectHeaderBytes, 4, 1))
    st.ck.That(!CorruptCellField(mut h, mut log, mut rng, CorruptClass.K1, obj.idx, cell_size, cage.OffShapeId, 4, 1))

    // Valid K2 corruption overwrites shape_id and records old/new values.
    old_sid := h.ShapeId(obj.idx)
    st.ck.That(CorruptCellField(mut h, mut log, mut rng, CorruptClass.K2, obj.idx, cell_size, cage.OffShapeId, 4, 2))
    new_sid := h.ShapeId(obj.idx)
    st.ck.That(log.AppliedCount() == 1 && log.AttemptedCount() == 4)
    entries := log.Entries()
    st.ck.That(entries.Len() == 1 && entries[0].class == CorruptClass.K2 && entries[0].old_val == u64(old_sid) && entries[0].new_val == u64(new_sid))

    // Valid K1 corruption overwrites inline slot at ObjectHeaderBytes (8-byte value word).
    st.ck.That(CorruptCellField(mut h, mut log, mut rng, CorruptClass.K1, obj.idx, cell_size, cage.ObjectHeaderBytes, 8, 3))
    st.ck.That(log.AppliedCount() == 2)
    st.ck.That(log.Entries()[1].class == CorruptClass.K1 && log.Entries()[1].width == 8)

    // Valid K3 corruption overwrites 4-byte elements field at OffElements.
    st.ck.That(CorruptCellField(mut h, mut log, mut rng, CorruptClass.K3, obj.idx, cell_size, cage.OffElements, 4, 4))
    st.ck.That(log.AppliedCount() == 3)
    st.ck.That(log.Entries()[2].class == CorruptClass.K3 && log.Entries()[2].width == 4)
    _ = word.Undefined
}

test "corrupt CorruptCellField safely mutates cage cells for K1/K2/K3 and logs every write" (sys: &System) {
    var a := Arena.New(sys.heap).Must()
    defer a.Free()
    var no_input: [1]u8 = [0]
    var st := CorruptHeapState(ck: string.Checks.New())
    string.RunOnHeap(&a, no_input[0..0], CorruptTestSecret, CorruptHeapBody, mut st).Must()
    Assert(st.ck.AllHeld())
}

test "corrupt child tier parser, planted fail parser, and real RunCorruptScript across K1 and planted checks" (sys: &System) {
    for name in ["default", "ray", "lockdown", "glint-first", "helios-o1-forced", "helios-o2-forced", "flags-on"] {
        t := ParseCorruptTier(name).Must()
        Assert(CorruptTierName(t) == name)
    }
    Assert(ParseCorruptTier("bogus-tier").IsNone())
    Assert(ParsePlantedCageFail("lower-canary").Must() == PlantedCageFail.LowerCanary)
    Assert(ParsePlantedCageFail("upper-canary").Must() == PlantedCageFail.UpperCanary)
    Assert(ParsePlantedCageFail("trusted-hash").Must() == PlantedCageFail.TrustedHash)
    Assert(ParsePlantedCageFail("none").Must() == PlantedCageFail.None)
    Assert(ParsePlantedCageFail("bogus").IsNone())

    // Real RunCorruptScript with K1 corruption passes cleanly (exit 0).
    opts_ok := CorruptRunOptions(
        tier: CorruptTier.Default,
        script_name: "corrupt-test.js",
        script_src: "var a = []; for (var i = 0; i < 20; i++) a.push({x: i}); a.length;\n",
        corrupt_cfg: some(CorruptConfig(class: CorruptClass.K1, rate: 10, seed: 42)),
        planted: PlantedCageFail.None,
        seed: some(42),
        timeout_ms: 0,
        nursery_blocks: 0,
        stress: 0,
        proposals: "",
        experimental_structs: false,
        spectre_index_mask: false,
    )
    Assert(RunCorruptScript(sys, &opts_ok, 0, 0, none, none) == 0)

    // Real RunCorruptScript with planted upper-canary failure detects SX32 and exits 73.
    opts_bad := CorruptRunOptions(
        tier: CorruptTier.Ray,
        script_name: "planted.js",
        script_src: "1 + 2;\n",
        corrupt_cfg: none,
        planted: PlantedCageFail.UpperCanary,
        seed: some(42),
        timeout_ms: 0,
        nursery_blocks: 0,
        stress: 0,
        proposals: "",
        experimental_structs: false,
        spectre_index_mask: false,
    )
    Assert(RunCorruptScript(sys, &opts_bad, 0, 0, none, none) == ExitSx32Violation)
}
