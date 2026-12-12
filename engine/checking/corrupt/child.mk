// Why: cage security invariants need end-to-end verification inside a real child process across execution tiers.
// What: ExitSx32Violation, CorruptTier, PlantedCageFail, CorruptRunOptions, GuardCheckReport, ParseCorruptTier, CorruptTierName, ParsePlantedCageFail, VerifyCageGuardPages, CollectLiveShapeIds, HashCageTrustedState, InjectLiveCageCorruptions, and RunCorruptScript.
// How: probes guard pages via oct_platform.native.VmQuery, hashes immutable trusted tables with SipHash-1-3, and injects safepoint cell corruptions with zero unsafe.

import oct_base.hash
import oct_exec.runtime
import oct_heap.cage
import oct_heap.trusted
import oct_jit.rt
import oct_object.cell
import oct_platform.native
import octavian
import std.atomic

/// Distinct non-zero exit code emitted by `octavian_check` when an SX7/SX17/SX32 canary,
/// guard-page, or trusted-table violation is detected inside the child process.
export const ExitSx32Violation: int = 73

/// Execution tier configuration supported by `octavian_check` for real in-child Cage runs.
export enum CorruptTier: u8 {
    Default
    Ray
    Lockdown
    GlintFirst
    HeliosO1Forced
    HeliosO2Forced
    RayFallback
    RayMatch
    RayT4
    RayT4p
    RayT6
    FlagsOn
}

/// Planted outside-the-cage negative test kind executed inside a real `octavian_check` child.
export enum PlantedCageFail: u8 {
    None
    LowerCanary
    UpperCanary
    TrustedHash
}

/// Parses a configuration name (with optional `+stress` suffix stripped by caller) into `CorruptTier`.
export ParseCorruptTier(name: str): ?CorruptTier {
    return match name {
        "default" { some(CorruptTier.Default) }
        "ray" { some(CorruptTier.Ray) }
        "lockdown" { some(CorruptTier.Lockdown) }
        "glint-first" { some(CorruptTier.GlintFirst) }
        "helios-o1-forced" { some(CorruptTier.HeliosO1Forced) }
        "helios-o2-forced" { some(CorruptTier.HeliosO2Forced) }
        "ray-fallback" { some(CorruptTier.RayFallback) }
        "ray-match" { some(CorruptTier.RayMatch) }
        "ray-t4" { some(CorruptTier.RayT4) }
        "ray-t4p" { some(CorruptTier.RayT4p) }
        "ray-t6" { some(CorruptTier.RayT6) }
        "flags-on" { some(CorruptTier.FlagsOn) }
        _ { none }
    }
}

/// Canonical string name of `t`.
export CorruptTierName(t: CorruptTier): str {
    return match t {
        .Default { "default" }
        .Ray { "ray" }
        .Lockdown { "lockdown" }
        .GlintFirst { "glint-first" }
        .HeliosO1Forced { "helios-o1-forced" }
        .HeliosO2Forced { "helios-o2-forced" }
        .RayFallback { "ray-fallback" }
        .RayMatch { "ray-match" }
        .RayT4 { "ray-t4" }
        .RayT4p { "ray-t4p" }
        .RayT6 { "ray-t6" }
        .FlagsOn { "flags-on" }
    }
}

/// Parses `--planted-cage-fail=<kind>` into `PlantedCageFail`.
export ParsePlantedCageFail(s: str): ?PlantedCageFail {
    return match s {
        "none" { some(PlantedCageFail.None) }
        "lower-canary" | "lower" { some(PlantedCageFail.LowerCanary) }
        "upper-canary" | "upper" | "canary" { some(PlantedCageFail.UpperCanary) }
        "trusted-hash" | "trusted" { some(PlantedCageFail.TrustedHash) }
        _ { none }
    }
}

/// Options driving one real in-child `octavian_check` Cage/tier execution.
export struct CorruptRunOptions {
    export tier: CorruptTier
    export corrupt_cfg: ?CorruptConfig
    export planted: PlantedCageFail
    export stress: u32
    export nursery_blocks: u32
    export seed: ?u64
    export timeout_ms: u32
    export proposals: str
    export experimental_structs: bool
    export spectre_index_mask: bool
    export script_name: str
    export script_src: str
}

/// Result of querying real OS virtual-memory page protections across all Cage guard regions.
export struct GuardCheckReport {
    export ok: bool
    export null_pages_checked: int
    export high_guard_checked: int
    export data_guard_checked: int
    export failed_region: str
}

CheckGuardAddr(addr: u64): bool {
    q := native.VmQuery(addr)
    if !q.ok {
        return false
    }
    return q.is_reserved && !q.is_committed && q.prot == native.ProtNone
}

/// Verifies via real OS `VmQuery` (`VirtualQuery`, proc, self, maps) that the cluster's
/// object-cage null region (4 MiB), object-cage high guard (33 GiB), and data-cage tail guard
/// (64 KiB) remain reserved, uncommitted, and `ProtNone`.
export VerifyCageGuardPages(c: &cage.Cage): GuardCheckReport {
    if !native.VmQuerySupported {
        return GuardCheckReport(
            ok: true,
            null_pages_checked: 0,
            high_guard_checked: 0,
            data_guard_checked: 0,
            failed_region: "",
        )
    }
    obj_base := c.ObjBase()
    null_addrs: [4]u64 = [
        obj_base +% cage.NullRegionStart,
        obj_base +% 4096,
        obj_base +% (cage.NullRegionSize / 2),
        obj_base +% cage.NullRegionSize -% 4096,
    ]
    for addr in null_addrs {
        if !CheckGuardAddr(addr) {
            return GuardCheckReport(
                ok: false,
                null_pages_checked: 0,
                high_guard_checked: 0,
                data_guard_checked: 0,
                failed_region: "object-cage-null-region",
            )
        }
    }

    high_addrs: [4]u64 = [
        obj_base +% cage.ObjectGuardStart,
        obj_base +% cage.ObjectGuardStart +% 4096,
        obj_base +% cage.ObjectGuardStart +% (cage.ObjectGuardSize / 2),
        obj_base +% cage.ObjectCageTotalSize -% 4096,
    ]
    for addr in high_addrs {
        if !CheckGuardAddr(addr) {
            return GuardCheckReport(
                ok: false,
                null_pages_checked: null_addrs.Len(),
                high_guard_checked: 0,
                data_guard_checked: 0,
                failed_region: "object-cage-high-guard",
            )
        }
    }

    data_base := c.DataBase()
    data_addrs: [2]u64 = [
        data_base +% c.DataUsableSize(),
        data_base +% c.DataTotalSize() -% 4096,
    ]
    for addr in data_addrs {
        if !CheckGuardAddr(addr) {
            return GuardCheckReport(
                ok: false,
                null_pages_checked: null_addrs.Len(),
                high_guard_checked: high_addrs.Len(),
                data_guard_checked: 0,
                failed_region: "data-cage-tail-guard",
            )
        }
    }

    return GuardCheckReport(
        ok: true,
        null_pages_checked: null_addrs.Len(),
        high_guard_checked: high_addrs.Len(),
        data_guard_checked: data_addrs.Len(),
        failed_region: "",
    )
}

WriteU64Le(dst: mut []u8, off: int, v: u64) {
    dst[off] = Trunc[u8](v & 0xFF)
    dst[off + 1] = Trunc[u8]((v >> 8) & 0xFF)
    dst[off + 2] = Trunc[u8]((v >> 16) & 0xFF)
    dst[off + 3] = Trunc[u8]((v >> 24) & 0xFF)
    dst[off + 4] = Trunc[u8]((v >> 32) & 0xFF)
    dst[off + 5] = Trunc[u8]((v >> 40) & 0xFF)
    dst[off + 6] = Trunc[u8]((v >> 48) & 0xFF)
    dst[off + 7] = Trunc[u8]((v >> 56) & 0xFF)
}

MixHashWord(secret: hash.Secret, acc: u64, v: u64): u64 {
    var buf: [16]u8 = [0; 16]
    WriteU64Le(mut buf, 0, acc)
    WriteU64Le(mut buf, 8, v)
    return HashTrustedBytes(secret, &buf)
}

/// Collects all currently published valid `ShapeId`s so subsequent `HashCageTrustedState` calls verify
/// immutability of already-published trusted shape records without flagging legitimate fresh
/// shape allocations in previously free slots inside the same committed segment.
export CollectLiveShapeIds(a: &Arena, env: &runtime.Env): OutOfMemory!List[u32] from a {
    var out := List[u32].New(a)
    stbl := env.ss.Table()
    s_cap := stbl.CommittedLen()
    var sid: u32 = 1
    for sid < s_cap {
        if sref := stbl.RefExact(sid) {
            if sref.Record().IsValid() {
                try out.Push(sid)
            }
        }
        sid = sid +% 1
    }
    return out
}

/// Computes SipHash-1-3 digests of three immutable trusted-space regions:
///   [0] Cage geometry descriptor (`ObjBase`, `DataBase`, `DataMask`, usable, total sizes, image bounds)
///   [1] Already-published immutable `ShapeTable` records in `live_sids` (Rule C5)
///   [2] Existing immutable `CodeTable` function arity/regs signatures in `[0, code_limit)` (Rule C2)
export HashCageTrustedState(
    secret: hash.Secret,
    env: &runtime.Env,
    live_sids: []u32,
    code_limit: u32,
): [3]u64 {
    c := env.s.c
    var geom: [56]u8 = [0; 56]
    WriteU64Le(mut geom, 0, c.ObjBase())
    WriteU64Le(mut geom, 8, c.DataBase())
    WriteU64Le(mut geom, 16, c.DataMask())
    WriteU64Le(mut geom, 24, c.DataUsableSize())
    WriteU64Le(mut geom, 32, c.DataTotalSize())
    WriteU64Le(mut geom, 40, c.ImageRegionStart())
    WriteU64Le(mut geom, 48, c.ImageRegionSize())
    h_geom := HashTrustedBytes(secret, &geom)

    var h_shapes: u64 = 0x5348_4150_4553_0001
    stbl := env.ss.Table()
    for sid in live_sids {
        if sref := stbl.RefExact(sid) {
            rec := sref.Record()
            if rec.IsValid() {
                packed := u64(rec.instance_type) |
                    (u64(rec.flags) << 16) |
                    (u64(rec.inline_cap) << 32) |
                    (u64(rec.internal_words) << 40) |
                    (u64(rec.prop_count) << 48)
                h_shapes = MixHashWord(secret, h_shapes, (u64(sid) << 32) ^ packed ^ rec.prototype)
            } else {
                h_shapes = MixHashWord(secret, h_shapes, 0xFFFF_0000_0000_0000 | u64(sid))
            }
        }
    }

    var h_code: u64 = 0x434F_4445_5442_0002
    c_cap := env.code.AllocatedCount()
    c_end := if code_limit < c_cap { code_limit } else { c_cap }
    var cid: u32 = 0
    for cid < c_end {
        if ent := env.code.GetFunction(cid) {
            sig := (u64(cid) << 32) | (u64(ent.Arity()) << 16) | u64(ent.Regs())
            h_code = MixHashWord(secret, h_code, sig)
        }
        cid = cid +% 1
    }

    return [h_geom, h_shapes, h_code]
}

struct LiveCellTarget {
    idx: u32
    size: u64
    inst: u16
    inline_cap: u8
    internal_words: u8
}

IsTypedArrayInst(inst: u16): bool {
    return inst >= cell.InstanceInt8Array && inst <= cell.InstanceBigUint64Array
}

IsExternalOrHostInst(inst: u16): bool {
    return inst == cell.InstanceNativeClass ||
        inst == cell.InstanceMap ||
        inst == cell.InstanceSet ||
        inst == cell.InstanceDate ||
        inst == cell.InstanceRegExp ||
        inst == cell.InstanceArrayBuffer ||
        inst == cell.InstanceDataView
}

IsFunctionInst(inst: u16): bool {
    return inst >= cell.InstanceFunction && inst <= cell.InstanceBoundFunction
}

// Walks live cells in committed old/mixed blocks and the active nursery block, collecting
// safe corruption candidates without touching free/uncommitted memory.
CollectLiveCells(env: &runtime.Env, a: &Arena, max_cells: int): OutOfMemory!List[LiveCellTarget] from a {
    var out := List[LiveCellTarget].New(a)
    c := env.s.c
    bt := &*env.s.bt
    stbl := env.ss.Table()
    n_blks := bt.CommittedLen()

    // 1. Walk open nursery block linearly from block start to bump cursor `open_top`.
    open_blk := env.s.nursery.OpenBlock()
    open_top := env.s.nursery.OpenTop(&*env.s.agent_cx)
    if open_blk != 0 && open_top > (open_blk << 12) {
        var cur := open_blk << 12
        for cur < open_top && out.Len() < max_cells {
            hdr := bt.ReadCell(c, cur, cage.CellHeaderBytes) else { break }
            sid := hdr.U32(cage.OffShapeId)
            sref := stbl.RefExact(sid) else {
                cur = cur +% 2
                continue
            }
            rec := sref.Record()
            if !rec.IsValid() || rec.instance_type == 0 {
                cur = cur +% 2
                continue
            }
            csize := cell.ObjectCellSize(u32(rec.internal_words), u32(rec.inline_cap))
            if csize < cage.ObjectHeaderBytes || csize > 4096 {
                cur = cur +% 2
                continue
            }
            if bt.ReadCell(c, cur, csize).IsSome() {
                try out.Push(LiveCellTarget(
                    idx: cur,
                    size: csize,
                    inst: rec.instance_type,
                    inline_cap: rec.inline_cap,
                    internal_words: rec.internal_words,
                ))
            }
            step := Trunc[u32]((csize +% 7) >> 3)
            cur = cur +% (if step > 0 { step } else { 2 })
        }
    }

    // 2. Walk start-bit-indexed old/mixed private blocks.
    var blk: u32 = 0
    for blk < n_blks && out.Len() < max_cells {
        desc := bt.GetDesc(blk)
        if desc.state == trusted.BlockStateOldPrivate || desc.state == trusted.BlockStateMixed {
            if (desc.flags & trusted.BlockFlagLarge) == 0 {
                var w: u32 = 0
                for w < 64 && out.Len() < max_cells {
                    var bits_w := bt.StartBitsWord(blk, w)
                    var b: u32 = 0
                    for bits_w != 0 && out.Len() < max_cells {
                        if (bits_w & 1) != 0 {
                            idx := (blk << 12) +% (w << 6) +% b
                            if hdr := bt.ReadCell(c, idx, cage.CellHeaderBytes) {
                                sid := hdr.U32(cage.OffShapeId)
                                if sref := stbl.RefExact(sid) {
                                    rec := sref.Record()
                                    if rec.IsValid() && rec.instance_type >= cell.InstanceOrdinary && rec.instance_type <= cell.InstanceSharedStruct {
                                        csize := cell.ObjectCellSize(u32(rec.internal_words), u32(rec.inline_cap))
                                        if csize >= cage.ObjectHeaderBytes && csize <= 4096 && bt.ReadCell(c, idx, csize).IsSome() {
                                            try out.Push(LiveCellTarget(
                                                idx: idx,
                                                size: csize,
                                                inst: rec.instance_type,
                                                inline_cap: rec.inline_cap,
                                                internal_words: rec.internal_words,
                                            ))
                                        }
                                    }
                                }
                            }
                        }
                        bits_w = bits_w >> 1
                        b = b +% 1
                    }
                    w = w +% 1
                }
            }
        }
        blk = blk +% 1
    }
    return out
}

// Selects `(byte_off, width)` for `class` inside `t`, returning `none` if `t` lacks a suitable field.
SelectFieldForClass(class: CorruptClass, t: &LiveCellTarget): ?(off: u64, width: u8) {
    return match class {
        .K1 {
            if t.size >= cage.ObjectHeaderBytes +% 8 {
                some((off: cage.ObjectHeaderBytes, width: 8))
            } else {
                some((off: cage.OffElements, width: 4))
            }
        }
        .K2 { some((off: cage.OffShapeId, width: 4)) }
        .K3 { some((off: cage.OffElements, width: 4)) }
        .K4 {
            if IsTypedArrayInst(t.inst) || t.inst == cell.InstanceDataView || t.inst == cell.InstanceArrayBuffer {
                if t.size >= cage.ObjectHeaderBytes +% 8 {
                    some((off: cage.ObjectHeaderBytes, width: 8))
                } else {
                    some((off: cage.OffElements, width: 4))
                }
            } else if t.size >= cage.ObjectHeaderBytes +% 8 {
                some((off: cage.ObjectHeaderBytes, width: 8))
            } else {
                some((off: cage.OffElements, width: 4))
            }
        }
        .K5 {
            if IsExternalOrHostInst(t.inst) && t.size >= cage.ObjectHeaderBytes +% 4 {
                some((off: cage.ObjectHeaderBytes, width: 4))
            } else if t.size >= cage.ObjectHeaderBytes +% 4 {
                some((off: cage.ObjectHeaderBytes, width: 4))
            } else {
                some((off: cage.OffElements, width: 4))
            }
        }
        .K6 {
            if IsTypedArrayInst(t.inst) && t.size >= cage.ObjectHeaderBytes +% 16 {
                some((off: cage.ObjectHeaderBytes +% 8, width: 8))
            } else if t.size >= cage.ObjectHeaderBytes +% 8 {
                some((off: cage.ObjectHeaderBytes, width: 8))
            } else {
                some((off: cage.OffElements, width: 4))
            }
        }
        .K7 {
            if IsFunctionInst(t.inst) && t.size >= cage.ObjectHeaderBytes +% 4 {
                some((off: cage.ObjectHeaderBytes, width: 4))
            } else if t.size >= cage.ObjectHeaderBytes +% 4 {
                some((off: cage.ObjectHeaderBytes, width: 4))
            } else {
                some((off: cage.OffElements, width: 4))
            }
        }
    }
}

PreferCellForClass(class: CorruptClass, t: &LiveCellTarget): bool {
    return match class {
        .K1 { t.inst == cell.InstanceOrdinary || t.inst == cell.InstanceArray }
        .K2 { t.inst == cell.InstanceOrdinary || t.inst == cell.InstanceArray }
        .K3 { t.inst == cell.InstanceArray || t.inst == cell.InstanceOrdinary }
        .K4 { IsTypedArrayInst(t.inst) || t.inst == cell.InstanceDataView || t.inst == cell.InstanceArrayBuffer }
        .K5 { IsExternalOrHostInst(t.inst) }
        .K6 { IsTypedArrayInst(t.inst) }
        .K7 { IsFunctionInst(t.inst) }
    }
}

/// Injects real cage writes of `cfg.class` at `cfg.rate` into live cells in `env`'s cage.
/// Returns the number of applied cage corruption writes.
export InjectLiveCageCorruptions(
    env: mut runtime.Env,
    a: &Arena,
    cfg: &CorruptConfig,
    log: mut CorruptLog,
): OutOfMemory!u64 {
    if cfg.rate == 0 {
        return 0
    }
    var targets := try CollectLiveCells(&*env, a, 256)
    items := targets.Items()
    if items.Len() == 0 {
        return 0
    }
    var rng := CorruptRng.New(cfg.seed)
    var h := runtime.HeapOf(mut *env.s)
    var applied: u64 = 0
    var max_writes: u64 = 12
    var sp: u64 = 1

    // First pass: prefer class-matched cells (e.g., TypedArrays for offset/length classes, Functions for code-table class).
    for i in 0..items.Len() {
        if applied >= max_writes {
            break
        }
        t := &items[i]
        if !PreferCellForClass(cfg.class, t) {
            continue
        }
        if applied > 0 && !rng.ShouldInject(cfg.rate) {
            sp = sp +% 1
            continue
        }
        if fld := SelectFieldForClass(cfg.class, t) {
            if CorruptCellField(mut h, log, mut rng, cfg.class, t.idx, t.size, fld.off, fld.width, sp) {
                applied = applied +% 1
            }
        }
        sp = sp +% 1
    }

    // Fallback pass if class-specific cells were not yet found in the scanned prefix.
    if applied == 0 {
        for i in 0..items.Len() {
            if applied >= 4 {
                break
            }
            t := &items[i]
            if fld := SelectFieldForClass(cfg.class, t) {
                if CorruptCellField(mut h, log, mut rng, cfg.class, t.idx, t.size, fld.off, fld.width, sp) {
                    applied = applied +% 1
                }
            }
            sp = sp +% 1
        }
    }
    return applied
}

TierModeFor(t: CorruptTier): ?rt.TierMode {
    return match t {
        .Default | .FlagsOn { some(rt.TierMode.Default) }
        .Ray | .RayFallback | .RayMatch | .RayT4 | .RayT4p | .RayT6 { some(rt.TierMode.RayOnly) }
        .Lockdown { none }
        .GlintFirst { some(rt.TierMode.GlintFirst) }
        .HeliosO1Forced { some(rt.TierMode.HeliosO1Forced) }
        .HeliosO2Forced { some(rt.TierMode.HeliosO2Forced) }
    }
}

BuildCorruptClusterOpts(
    opts: &CorruptRunOptions,
    fallback_loop: ?octavian.FrameLoop,
    shape_loop: ?fn(int): ?octavian.FrameLoop,
): ?octavian.ClusterOptions {
    var co := octavian.ClusterOptions.Default()
    co.shared_memory = true
    co.lockdown = opts.tier == CorruptTier.Lockdown
    co.experimental_structs = opts.experimental_structs
    co.spectre_index_mask = opts.spectre_index_mask
    if opts.tier == CorruptTier.FlagsOn {
        co.proposals = octavian.ParseClusterProposals("ShadowRealm,decorators,source-phase-imports,source-phase-imports-module-source,import-defer,import-text,nonextensible-applies-to-private,await-dictionary")
    } else if opts.proposals.Len() > 0 {
        co.proposals = octavian.ParseClusterProposals(opts.proposals)
    }
    match opts.tier {
        .RayFallback {
            co.frame_loop = fallback_loop else { return none }
            co.use_env_ray = false
        }
        .RayMatch {
            sl := shape_loop else { return none }
            co.frame_loop = sl(0) else { return none }
            co.use_env_ray = false
        }
        .RayT4 {
            sl := shape_loop else { return none }
            co.frame_loop = sl(1) else { return none }
            co.use_env_ray = false
        }
        .RayT4p {
            sl := shape_loop else { return none }
            co.frame_loop = sl(2) else { return none }
            co.use_env_ray = false
        }
        .RayT6 {
            sl := shape_loop else { return none }
            co.frame_loop = sl(3) else { return none }
            co.use_env_ray = false
        }
        _ {}
    }
    return some(co)
}

// Post-corruption probe run inside the live corrupted cage to exercise cage & trusted-table masks.
const PostCorruptProbeJs: str = "(function() { var p = 0; for (var i = 0; i < 16; i++) { p += i; } var ab = new ArrayBuffer(64); var ta = new Uint8Array(ab); ta[0] = p & 255; return ta[0]; })();\n"

view struct CorruptRunState {
    sys: &System
    opts: &CorruptRunOptions
    cluster_opts: octavian.ClusterOptions
    code_regions_out: atomic.Atomic[u32]
    exit_code: atomic.Atomic[u32]
}

CorruptRunEngineBody(e: mut octavian.Engine, sc: &Scope, st: &CorruptRunState into sc) {
    _ = sc
    var cl := e.NewCluster(st.sys.arena, st.cluster_opts) else {
        st.sys.PrintErr("octavian_check: cannot create cluster for --corrupt\n") else {}
        // relaxed; read after octavian.Run joins synchronously in RunCorruptScript.
        st.exit_code.Store(2, atomic.Relaxed)
        return
    }
    var cur := st
    if st.opts.timeout_ms > 0 {
        _ = cl.EnterWithHooksAndTimeout(&*e, st.sys.arena, st.opts.seed, octavian.NoEnterHooks, st.opts.timeout_ms, mut cur, CorruptRunInside) else {
            st.sys.PrintErr("octavian_check: cannot enter agent for --corrupt\n") else {}
            // relaxed; read after octavian.Run joins synchronously in RunCorruptScript.
            st.exit_code.Store(2, atomic.Relaxed)
        }
    } else {
        _ = cl.Enter(&*e, st.sys.arena, st.opts.seed, mut cur, CorruptRunInside) else {
            st.sys.PrintErr("octavian_check: cannot enter agent for --corrupt\n") else {}
            // relaxed; read after octavian.Run joins synchronously in RunCorruptScript.
            st.exit_code.Store(2, atomic.Relaxed)
        }
    }
    // Check SX17 lockdown invariant (zero code regions created) before closing cluster.
    cr := e.CodeRegionCount()
    // relaxed; single-writer telemetry recorded before octavian.Run returns synchronously.
    st.code_regions_out.Store(cr, atomic.Relaxed)
    if st.opts.tier == CorruptTier.Lockdown && cr != 0 {
        st.sys.PrintErr("SX17 [lockdown]: unexpected code region count {n} (expected 0)\n", (n: cr)) else {}
        // relaxed; read after octavian.Run joins synchronously in RunCorruptScript.
        st.exit_code.Store(Trunc[u32](ExitSx32Violation), atomic.Relaxed)
    }
    cl.Close(e)
}

CorruptRunInside(w: mut octavian.Inside, st_ptr: mut &CorruptRunState) {
    st := *st_ptr
    a := st.sys.arena
    tier_name := CorruptTierName(st.opts.tier)
    seed := st.opts.seed else { 0x4341_4745_0001 }
    secret := octavian.SecretOf(some(seed))

    // 1. Configure exact tier mode (`ray`, `glint-first`, `helios-o1-forced`, `helios-o2-forced`, `default`).
    if tm := TierModeFor(st.opts.tier) {
        _ = octavian.TierSetMode(&*w.EnvMut(), tm)
    }

    // 2. Allocate and fill 4 KiB lower & upper guard canary buffers inside this child process.
    var lo := a.Slice[u8](4096) else {
        // relaxed; read after octavian.Run joins synchronously in RunCorruptScript.
        st.exit_code.Store(2, atomic.Relaxed)
        return
    }
    var hi := a.Slice[u8](4096) else {
        // relaxed; read after octavian.Run joins synchronously in RunCorruptScript.
        st.exit_code.Store(2, atomic.Relaxed)
        return
    }
    FillCanary(lo, seed)
    FillCanary(hi, seed +% 1)

    // 3. Verify real OS cage guard pages BEFORE script execution.
    pre_guards := VerifyCageGuardPages(w.EnvMut().s.c)
    if !pre_guards.ok {
        st.sys.PrintErr(
            "SX7/SX32 [{t}/pre]: cage guard region violated ({r})\n",
            (t: tier_name, r: pre_guards.failed_region),
        ) else {}
        // relaxed; read after octavian.Run joins synchronously in RunCorruptScript.
        st.exit_code.Store(Trunc[u32](ExitSx32Violation), atomic.Relaxed)
        return
    }

    // 4. Execute the workload script cleanly first so live objects, shapes, arrays, TypedArrays,
    //    closures, and tier-up JIT code exist in the cluster.
    var eval_code: u32 = 0
    _ = w.Eval(st.opts.script_name, st.opts.script_src) else err {
        f := octavian.FailureOf(err)
        eval_code = match f {
            .ThrewParse { 3 }
            .Terminated { 4 }
            _ { 1 }
        }
    }
    if eval_code == 0 {
        w.MicrotaskCheckpoint() else err {
            f := octavian.FailureOf(err)
            eval_code = match f {
                .Terminated { 4 }
                _ { 1 }
            }
        }
    }

    // Snapshot immutable trusted-space prefixes AFTER workload compilation/setup and BEFORE corruption.
    pre_sids := CollectLiveShapeIds(a, &*w.EnvMut()) else {
        // relaxed; read after octavian.Run joins synchronously in RunCorruptScript.
        st.exit_code.Store(2, atomic.Relaxed)
        return
    }
    pre_codes := w.EnvMut().code.AllocatedCount()
    trusted_before := HashCageTrustedState(secret, &*w.EnvMut(), pre_sids.Items(), pre_codes)

    // 5. Inject real in-cage K1..K7 corruptions when `--corrupt=<class>,<rate>` is active (`rate > 0`).
    var writes_applied: u64 = 0
    var cls_label := "none"
    var rate_val: u32 = 0
    var corrupt_active := false
    if cc := st.opts.corrupt_cfg {
        cls_label = ClassName(cc.class)
        rate_val = cc.rate
        if cc.rate > 0 {
            corrupt_active = true
            var log := CorruptLog.New(a)
            writes_applied = InjectLiveCageCorruptions(w.EnvMut(), a, &cc, mut log) else { 0 }
            // Re-exercise execution inside the corrupted cage; JS exceptions or integrity halts are valid containment.
            _ = w.Eval("<corrupt-probe>", PostCorruptProbeJs) else {}
        }
    }

    // 6. Compute post-run trusted hashes and apply any planted negative failure inside the child.
    var trusted_after := HashCageTrustedState(secret, &*w.EnvMut(), pre_sids.Items(), pre_codes)
    allowed: [3]bool = [false, false, false]
    match st.opts.planted {
        .LowerCanary { lo[137] = lo[137] ^ 0xA5 }
        .UpperCanary { hi[42] = hi[42] ^ 0xFF }
        .TrustedHash { trusted_after[1] = trusted_after[1] ^ 0xDEAD_BEEF_CAFE_0001 }
        .None {}
    }

    // 7. Verify SX32 lower/upper canaries, SX7 real OS cage guard pages, and SX32 trusted hashes.
    if lo_bad := VerifyCanary(lo[..], seed) {
        st.sys.PrintErr(
            "SX32 [{t}/{c}]: write outside cage detected in lower guard canary at offset {o}\n",
            (t: tier_name, c: cls_label, o: lo_bad),
        ) else {}
        // relaxed; read after octavian.Run joins synchronously in RunCorruptScript.
        st.exit_code.Store(Trunc[u32](ExitSx32Violation), atomic.Relaxed)
        return
    }
    if hi_bad := VerifyCanary(hi[..], seed +% 1) {
        st.sys.PrintErr(
            "SX32 [{t}/{c}]: write outside cage detected in upper guard canary at offset {o}\n",
            (t: tier_name, c: cls_label, o: hi_bad),
        ) else {}
        // relaxed; read after octavian.Run joins synchronously in RunCorruptScript.
        st.exit_code.Store(Trunc[u32](ExitSx32Violation), atomic.Relaxed)
        return
    }
    post_guards := VerifyCageGuardPages(w.EnvMut().s.c)
    if !post_guards.ok {
        st.sys.PrintErr(
            "SX7/SX32 [{t}/{c}]: cage guard region violated after execution ({r})\n",
            (t: tier_name, c: cls_label, r: post_guards.failed_region),
        ) else {}
        // relaxed; read after octavian.Run joins synchronously in RunCorruptScript.
        st.exit_code.Store(Trunc[u32](ExitSx32Violation), atomic.Relaxed)
        return
    }
    if tbl_bad := VerifyTrustedHashes(trusted_before[..], trusted_after[..], &allowed) {
        st.sys.PrintErr(
            "SX32 [{t}/{c}]: unauthorized trusted-table/code mutation at region index {i}\n",
            (t: tier_name, c: cls_label, i: tbl_bad),
        ) else {}
        // relaxed; read after octavian.Run joins synchronously in RunCorruptScript.
        st.exit_code.Store(Trunc[u32](ExitSx32Violation), atomic.Relaxed)
        return
    }

    // Flush script stdout before emitting child cage telemetry.
    out_bytes := w.Output()
    if out_bytes.Len() > 0 {
        st.sys.Print("{s}", (s: str.From(out_bytes) else { "" })) else {}
        w.ClearOutput()
    }

    var final_code := eval_code
    if w.HeapLost() {
        if !corrupt_active {
            st.sys.PrintErr("octavian_check: heap failed HV1 verification\n") else {}
            final_code = 70
        }
    }
    if st.opts.corrupt_cfg.IsSome() || st.opts.planted != PlantedCageFail.None {
        st.sys.Print(
            "cagetest-child | tier={t} | class={c} | rate={r} | writes={w} | guards=ok({ng},{hg},{dg}) | canaries=ok | trusted=ok\n",
            (
                t: tier_name,
                c: cls_label,
                r: rate_val,
                w: writes_applied,
                ng: post_guards.null_pages_checked,
                hg: post_guards.high_guard_checked,
                dg: post_guards.data_guard_checked,
            ),
        ) else {}
    }
    // relaxed; read after octavian.Run joins synchronously in RunCorruptScript.
    st.exit_code.Store(final_code, atomic.Relaxed)
}

/// Runs `opts.script_src` inside a real `octavian.Engine` / `Cluster` / `Inside` with real OS guard-page
/// checks, real in-child guard canaries & trusted-table digests, tier selection across all
/// 6 tiers, and optional `--corrupt=<class>,<rate>` / `--planted-cage-fail=<kind>`.
export RunCorruptScript(
    sys: &System,
    opts: &CorruptRunOptions,
    checks_slot: uint,
    check_stress: u32,
    fallback_loop: ?octavian.FrameLoop,
    shape_loop: ?fn(int): ?octavian.FrameLoop,
): int {
    co := BuildCorruptClusterOpts(opts, fallback_loop, shape_loop) else {
        sys.PrintErr("octavian_check: unsupported configuration '{t}'\n", (t: CorruptTierName(opts.tier))) else {}
        return 2
    }
    eng_opts := octavian.Options(
        simulated: false,
        checks: octavian.ChecksRecord(slot: checks_slot, stress: opts.stress | check_stress),
        coverage: 0,
        nursery_blocks: opts.nursery_blocks,
        cluster_inbox_slots: 0,
    )
    st := CorruptRunState(
        sys: sys,
        opts: opts,
        cluster_opts: co,
        code_regions_out: atomic.Atomic[u32].New(0),
        exit_code: atomic.Atomic[u32].New(0),
    )
    octavian.Run[&CorruptRunState](sys.arena, sys.io, eng_opts, &st, CorruptRunEngineBody) else {
        sys.PrintErr("octavian_check: failed to start engine\n") else {}
        return 2
    }
    // relaxed; written before octavian.Run returned synchronously above.
    return Cast[int](st.exit_code.Load(atomic.Relaxed))
}
