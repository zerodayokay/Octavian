// Why: end-to-end staged compilation of verified bytecode must fold constants and pass all release verifiers.
//
// What: staged integration tests compiling ordinary and blinded JS functions through Spectrum, Helios O1,
// allocation, instruction selection, witness emission, and LLVM disassembly checks.
//
// How: builds verified CodeRecords, verifies IR/mach/stack-map/unwind invariants, and checks folded return code.

import glint
import helios
import helios_ir
import helios_x64
import layout
import oct_base.bits
import oct_base.hash
import oct_front.lumen
import lumen_verify = oct_front.lumen.verify
import oct_front.spectrum.ops
import oct_front.spectrum.sem
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import oct_platform.cpu
import oct_platform.vm
import masm
import masm_x64
import verify_rel

struct FoldNoChildren {
    unused: u8
}

impl lumen_verify.ChildCaptures for FoldNoChildren {
    Captures(&self, fn_index: u32): ?[]lumen.CaptureDesc from self {
        return none
    }
}

test "Helios staged fold: verified ordinary 17 + 19 selects a constant return" (sys: &System) {
    a := sys.arena
    for directive in [true, false] {
        source := if directive {
            "function fold() { 'use strict'; return 17 + 19 }"
        } else {
            "'use strict'; function fold() { return 17 + 19 }"
        }
        var reservations := vm.ReservationTable.New(a)
        defer reservations.Close()
        var space := trusted.TrustedSpace.New(a, mut reservations, 41, 1024 * 1024).Must()
        var pool := trusted.TrustedPool.New(mut space, &reservations)
        var alloc := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
        (table, cap) := trusted.CodeTable.NewWithVerifyCap(32, 16).Must()
        var ct := table
        parsed := glint.DrvVerifiedFunction(a, source).Must()
        index := lumen.MakeFunction(mut ct, &alloc, a, &parsed).Must()
        FoldPublish(a, &cap, &ct, index).Must()
        image := ct.States().Verified(index).Must()
        rec := lumen.ReadImage(a, image.Bytes()).Must()
        Assert(ct.FreeImages(&alloc) == 1)
        ct.ReleaseWithVerifyCap(cap)
        Assert(alloc.Release().leaked_blocks == 0)
        pool.Close()
        Assert(space.Teardown(mut reservations) == 0)

        Assert(rec.kind == lumen.FunctionKind.Normal && (rec.flags & lumen.FlagStrict) != 0)
        code := rec.code.Items()
        first := lumen.DecodeInstruction(code, 0).Must()
        if directive {
            Assert(first.op == ops.Op.LdConst)
        }
        ld := if directive { lumen.DecodeInstruction(code, first.len).Must() } else { first }
        add := lumen.DecodeInstruction(code, ld.pc + ld.len).Must()
        ret_bytecode := lumen.DecodeInstruction(code, add.pc + add.len).Must()
        Assert(ld.op == ops.Op.LdInt && ld.operands[1].val == 17)
        Assert(add.op == ops.Op.AddImm && add.operands[2].val == 19)
        Assert(ret_bytecode.op == ops.Op.Return && ret_bytecode.operands[0].val == add.operands[0].val)
        Assert(ld.operands[0].val == add.operands[1].val)

        // Stage an int32 profile at the actual instruction's sole feedback slot, without running the function.
        Assert(rec.slots.Len() == 1 && add.operands[3].val == 0)
        var profiles := [helios.BuildEmptyProfile()]
        profiles[0].types = sem.FbInt32
        var g := helios_ir.Graph.New(a)
        var b := helios.Builder.New(a, helios.CompileInput(rec: &rec, profiles: profiles[..]), helios.BuildFrame.Outer())
        try b.EnterDefault(mut g)
        var p := helios.BuildPass.New(a, b, helios.LowSpectrum.New(a, helios.LowStubSource(unused: 0)), LowNoHeld(unused: 0), 0)
        _ = try helios.RunStepped(mut p, mut g, helios.DefaultStepBudget)
        try VerifySsa(&g, a)

        var checked_add := helios_ir.NoNode
        var checks := 0
        var left_checked := false
        var imm_checked := false
        var directive_call := helios_ir.NoNode
        var directive_state := helios_ir.NoFrameState
        for i in 0..g.NodeCount() {
            n := Trunc[u32](i)
            if !helios_ir.IsLiveNode(&g, n) {
                continue
            }
            nd := g.NodeAt(n)
            if nd.op == helios_ir.Op.Int32AddChecked || nd.op == helios_ir.Op.CheckTag {
                Assert(nd.frame_state != helios_ir.NoFrameState)
                fs := g.FrameStateAt(nd.frame_state)
                Assert(fs.offset == add.pc && fs.pending == helios_ir.NoReg)
            }
            match nd.op {
                .Int32AddChecked {
                    Assert(checked_add == helios_ir.NoNode && nd.check == helios_ir.CheckKind.NoOverflow)
                    checked_add = n
                }
                .CheckTag {
                    Assert(nd.check == helios_ir.CheckKind.Int32 && nd.imm == u64(u8(helios_ir.TagKind.Int32)))
                    v := g.NodeAt(g.Input(n, 0))
                    Assert(v.op == helios_ir.Op.ConstTagged)
                    left_checked = left_checked || v.imm == word.BoxInt32(17)
                    imm_checked = imm_checked || v.imm == word.BoxInt32(19)
                    checks += 1
                }
                .CallGeneric {
                    Assert(directive && directive_call == helios_ir.NoNode && nd.imm == u64(ops.OpCode(first.op)))
                    Assert(nd.frame_state != helios_ir.NoFrameState)
                    fs := g.FrameStateAt(nd.frame_state)
                    Assert(fs.offset == ld.pc && fs.pending == Trunc[u32](first.operands[0].val))
                    directive_call = n
                    directive_state = nd.frame_state
                }
                _ {}
            }
        }
        Assert(checked_add != helios_ir.NoNode && checks == 2 && left_checked && imm_checked)
        Assert(directive == (directive_call != helios_ir.NoNode))
        var eliminate := try helios.LinRedundancy.New(a, &g, helios.LinScope.Block)
        _ = try helios.RunStepped(mut eliminate, mut g, helios.DefaultStepBudget)
        Assert(eliminate.removed == 2)
        var fold := try helios.LinConstFold.New(a, &g)
        _ = try helios.RunStepped(mut fold, mut g, helios.DefaultStepBudget)
        folded := g.NodeAt(checked_add)
        Assert(folded.op == helios_ir.Op.ConstInt32 && folded.imm == 36 && folded.frame_state == helios_ir.NoFrameState)
        var clean := try helios.LinCopyProp.New(a, &g)
        _ = try helios.RunStepped(mut clean, mut g, helios.DefaultStepBudget)
        try VerifySsa(&g, a)
        var returns := 0
        var directive_calls := 0
        for i in 0..g.NodeCount() {
            n := Trunc[u32](i)
            if !helios_ir.IsLiveNode(&g, n) {
                continue
            }
            op := g.Op(n)
            Assert(op != helios_ir.Op.Int32AddChecked && op != helios_ir.Op.Int32Add && op != helios_ir.Op.CheckTag)
            if op == helios_ir.Op.Return {
                v := g.Input(n, 0)
                Assert(g.Op(v) == helios_ir.Op.ConstTagged && g.NodeAt(v).imm == word.BoxInt32(36))
                returns += 1
            }
            if op == helios_ir.Op.CallGeneric {
                Assert(n == directive_call && g.NodeAt(n).frame_state == directive_state)
                directive_calls += 1
            }
        }
        Assert(returns == 1 && directive_calls == (if directive { 1 } else { 0 }))

        l := try helios.LsraRun(mut g, helios_ir.Abi.Win64, a, helios.DefaultStepBudget)
        Assert(l.IsDone())
        Assert((try verify_rel.AllocFirstFinding(l.Func(), l.Alloc(), a)).IsNone())
        Assert((try verify_rel.AllocCheck(l.Func(), l.Alloc(), a)).IsNone())
        selected := try helios_x64.IselRun(&g, l.Func(), l.Alloc(), cpu.FeatureSet.Baseline, a)
        f := &selected.func
        al := &selected.alloc
        Assert((try verify_rel.AllocFirstFinding(f, al, a)).IsNone())
        Assert((try verify_rel.AllocCheck(f, al, a)).IsNone())
        if directive {
            // The local directive's LdConst still needs a call path outside the diagnostic witness.
            shim := RowsTFind(f, helios_x64.MopX64.CallShim)
            Assert(shim != helios_ir.NoMachIndex)
            inst := f.InstAt(shim)
            Assert(inst.node == directive_call && inst.state == directive_state && inst.imm == u64(ops.OpCode(first.op)))
            _ = helios_x64.EmitFoldWitness(f, al, index, a) else { continue }
            Assert(false)
        }

        Assert(f.BlockCount() == 2 && f.EdgeCount() == 1)
        Assert(l.Alloc().ExitCount() == 0 && al.ExitCount() == 0)
        entry := f.BlockAt(0)
        Assert(entry.ninsts == 1 && entry.nsuccs == 1 && f.EdgeAt(entry.succs_at).to == 1)
        jump := entry.insts_at
        Assert(f.InstAt(jump).op == u16(helios_x64.MopX64.Jmp))
        Assert(al.EdgeMoves(entry.succs_at).Len() == 0)
        Assert(al.MovesAt(helios_ir.PointBefore(jump)).Len() == 0 && al.MovesAt(helios_ir.PointAfter(jump)).Len() == 0)

        witness := try helios_x64.EmitFoldWitness(f, al, index, a)
        Assert(0 < witness.entry_jump && witness.entry_jump < witness.body)
        Assert(witness.body < witness.return_jump && witness.return_jump < witness.epilogue)
        Assert(witness.epilogue < witness.bytes.Len())
        listing := try masm_x64.Disassemble(sys, witness.bytes[witness.body..witness.return_jump], false)
        if !listing.found {
            Assert(!masm_x64.ObjdumpRequired(sys))
            return
        }
        lines := try masm_x64.Instructions(a, listing.text)
        want := try a.Fmt("movabs\trax, -0x{w:x}", (w: 0 -% word.BoxInt32(36)))
        if lines.Len() != 1 || lines.Items()[0] != want {
            sys.PrintErr("unexpected return block (wanted {want}):\n{text}", (want: want, text: listing.text)) else {}
        }
        Assert(lines.Len() == 1 && lines.Items()[0] == want)
    }
}

FoldCandidateRefusal(a: &Arena, ct: &trusted.CodeTable, function: u32, slot: &trusted.PreparedCodeObjectReservation): ?layout.CompileErrorKind {
    _ = helios_x64.CompileHeliosFold(a, ct, function, slot) else err { return some(err.kind) }
    return none
}

FoldPublish(a: &Arena, cap: &trusted.VerifyCap, ct: &trusted.CodeTable, function: u32): lumen_verify.VerifyError!void {
    var verifier := lumen_verify.Verifier.New(a)
    limits := lumen_verify.Limits(intrinsics: 0, runtime_fns: 0, messages: 0, module_vars: 0)
    try lumen_verify.VerifyAndPublish(mut verifier, a, cap, ct.States(), function, &limits, &FoldNoChildren(unused: 0))
}

test "Helios staged fold artifact: verified sources own the exact J44 bytes, stack maps and unwind labels" (sys: &System) {
    a := sys.arena
    var reservations := vm.ReservationTable.New(a)
    defer reservations.Close()
    var space := trusted.TrustedSpace.New(a, mut reservations, 41, 1024 * 1024).Must()
    var pool := trusted.TrustedPool.New(mut space, &reservations)
    var alloc := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    (table, cap) := trusted.CodeTable.NewPreparedWithVerifyCap(32, 16).Must()
    var ct := table
    sources := [
        "'use strict'; function fold() { return 17 + 19 }",
        "'use strict'; function fold() { return 11 + 13 }",
        "function fold() { 'use strict'; return 17 + 19 }",
        "'use strict'; function fold() { return 2147483647 + 1 }",
        "'use strict'; function fold(a) { return 17 + 19 }",
        "'use strict'; function fold() { return this + 19 }",
        "'use strict'; function fold() { let x = 17; return x + 19 }",
        "'use strict'; function fold() { if (this) return 17 + 19; return 11 + 13 }",
    ]
    for i, source in sources {
        rec := glint.DrvVerifiedFunction(a, source).Must()
        index := lumen.MakeFunction(mut ct, &alloc, a, &rec).Must()
        slot := ct.ReservePreparedCodeObject(trusted.CodeKindHeliosFn).Must()
        Assert(FoldCandidateRefusal(a, &ct, index, &slot).Must() == layout.CompileErrorKind.Verify)
        FoldPublish(a, &cap, &ct, index).Must()
        if i >= 2 {
            Assert(FoldCandidateRefusal(a, &ct, index, &slot).Must() == layout.CompileErrorKind.Unsupported)
            Assert(ct.CancelPreparedCodeObjectReservation(&slot))
            continue
        }
        if i == 0 {
            wrong_kind := ct.ReservePreparedCodeObject(trusted.CodeKindGlintFn).Must()
            Assert(FoldCandidateRefusal(a, &ct, index, &wrong_kind).Must() == layout.CompileErrorKind.Verify)
            Assert(ct.CancelPreparedCodeObjectReservation(&wrong_kind))
            Assert(FoldCandidateRefusal(a, &ct, index + ct.CommittedLen(), &slot).Must() == layout.CompileErrorKind.Verify)
            Assert(FoldCandidateRefusal(a, &ct, slot.Index(), &slot).Must() == layout.CompileErrorKind.Verify)
        }
        artifact := helios_x64.CompileHeliosFold(a, &ct, index, &slot).Must()
        Assert(artifact.FunctionIndex() == index && artifact.Image().Addr() == ct.States().Verified(index).Must().Ref().Addr())
        Assert(artifact.Reservation().Index() == slot.Index() && artifact.StillPending(&ct))
        Assert(ct.GetCodeObject(slot.Index()).IsNone())
        value: i32 = if i == 0 { 36 } else { 24 }
        native := artifact.Native()
        bytes := native.Bytes()
        Assert(native.frame.allocation < native.body && native.body < native.return_jump)
        Assert(native.return_jump < native.slow && native.slow < native.validate_return)
        jump := native.return_jump
        if bytes[jump] == 0xEB {
            Assert(jump + 2 == native.slow && jump + 2 + int(Trunc[i8](bytes[jump + 1])) == native.exit)
        } else {
            Assert(bytes[jump] == 0xE9 && jump + 5 == native.slow)
            var disp: u32 = 0
            for b in 0..4 {
                disp |= u32(bytes[jump + 1 + b]) << Trunc[u32](8 * b)
            }
            Assert(jump + 5 + int(Trunc[i32](disp)) == native.exit)
        }
        Assert(native.validate_return < native.detour && native.detour < native.detour_leave)
        Assert(native.detour_leave < native.detour_jump && native.detour_jump < native.exit)
        cold := native.cold_unwind
        Assert(native.exit < cold.limit_start && cold.depth_leave < bytes.Len())
        Assert(native.frame.stack_bytes == masm.ShimShadowBytes - layout.HeliosClosure)
        Assert(cold.limit_leave == native.cold_returns[1] && cold.depth_leave == native.cold_returns[2])

        // The selected instruction and the jump to the balanced epilogue occupy distinct ranges.
        listing := masm_x64.Disassemble(sys, bytes[native.body..native.return_jump], false).Must()
        if listing.found {
            lines := masm_x64.Instructions(sys.arena, listing.text).Must()
            want := sys.arena.Fmt("movabs\trax, -0x{w:x}", (w: 0 -% word.BoxInt32(value))).Must()
            Assert(lines.Len() == 1 && lines.Items()[0] == want)
        } else {
            Assert(!masm_x64.ObjdumpRequired(sys))
        }

        pcs := [native.validate_return, native.cold_returns[0], native.cold_returns[1], native.cold_returns[2]]
        shims := [masm.ShimId.Validate, masm.ShimId.Interrupt, masm.ShimId.StackRangeError, masm.ShimId.DepthRangeError]
        maps := stack.StackMaps.Of(artifact.MapWords())
        Assert(maps.Count() == 4)
        var calls := 0
        var objects := 0
        var tails := 0
        var end := 0
        for r in native.Relocs() {
            at := int(r.at)
            Assert(r.aux == 0 && at >= end && at + r.kind.Width() <= bytes.Len())
            Assert(at < native.body || at >= native.return_jump)
            end = at + r.kind.Width()
            match r.kind {
                .Imm32CodeObject {
                    Assert(r.arg == artifact.Reservation().Index())
                    objects += 1
                }
                .SharedStub {
                    Assert(r.arg == masm.SharedStubId.EnterRay.Id() && bytes[at - 1] == 0xE9)
                    Assert(at - 1 == native.detour_jump || end == cold.depth_start)
                    tails += 1
                }
                .ShimSlot {
                    Assert(calls < 4 && end == pcs[calls] && r.arg == shims[calls].Slot())
                    Assert(bytes[at - 2] == 0xFF && bytes[at - 1] == 0x15)
                    pc := Trunc[u32](end)
                    m := maps.Lookup(pc).Must()
                    Assert(m.Len() == 1)
                    home := m.Slot(0)
                    Assert(home.rbp_offset == i64(layout.HeliosClosure) && home.tagged)
                    Assert(maps.Lookup(pc - 1).IsNone() && maps.Lookup(pc + 1).IsNone())
                    calls += 1
                }
                _ { Assert(false) }
            }
        }
        Assert(calls == 4 && objects == 4 && tails == 2)
        Assert(ct.CancelPreparedCodeObjectReservation(&slot) && !artifact.StillPending(&ct))
        Assert(FoldCandidateRefusal(a, &ct, index, &slot).Must() == layout.CompileErrorKind.Verify)
    }
    Assert(ct.FreeImages(&alloc) == Trunc[u32](sources.Len()))
    ct.ReleaseWithVerifyCap(cap)
    Assert(alloc.Release().leaked_blocks == 0)
    pool.Close()
    Assert(space.Teardown(mut reservations) == 0)
}

FoldPoolTarget(bytes: []u8, at: int): ?int {
    d := bits.ReadU32LE(bytes, at + 3) else { return none }
    return some(at + 7 + int(Trunc[i32](d)))
}

FoldRelocationError(artifact: &helios_x64.HeliosBlindedFoldArtifact, a: &Arena, base: u64,
    shim_table: u64, enter_ray: u64, reach: &masm_x64.Reach): ?layout.CompileErrorKind {
    _ = artifact.Relocate(a, base, shim_table, enter_ray, reach) else err { return some(err.kind) }
    return none
}

test "Helios staged blinded fold: exact seed and reserved index survive pool-inclusive relocation" (sys: &System) {
    a := sys.arena
    var reservations := vm.ReservationTable.New(a)
    defer reservations.Close()
    var space := trusted.TrustedSpace.New(a, mut reservations, 41, 1024 * 1024).Must()
    var pool := trusted.TrustedPool.New(mut space, &reservations)
    var alloc := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    (table, cap) := trusted.CodeTable.NewPreparedWithVerifyCap(32, 16).Must()
    var ct := table
    rec := glint.DrvVerifiedFunction(a, "'use strict'; function fold() { return 17 + 19 }").Must()
    function := lumen.MakeFunction(mut ct, &alloc, a, &rec).Must()
    FoldPublish(a, &cap, &ct, function).Must()
    seed := hash.Secret.New(0x1357_9BDF_2468_ACE0, 0x5313_3C21_A054_F3EA)
    value := word.BoxInt32(36)
    var prior: u64 = 0
    var validate_prefix: u32 = 0
    for _ in 0..2 {
        slot := ct.ReservePreparedCodeObject(trusted.CodeKindHeliosFn).Must()
        artifact := helios_x64.CompileBlindedHeliosFold(a, &ct, function, &slot, seed).Must()
        fold := artifact.Fold()
        Assert(fold.FunctionIndex() == function && fold.Image().Addr() == ct.States().Verified(function).Must().Ref().Addr())
        Assert(fold.Reservation().Index() == slot.Index() && fold.StillPending(&ct))
        native := fold.Native()
        code := native.Bytes()
        stored := native.Storage()
        Assert(stored.Len() > code.Len())
        for i, b in code {
            Assert(stored[i] == b)
        }
        validate_prefix = bits.ReadU32LE(code, native.validate_return - 8).Must()
        Assert(native.return_jump - native.body == 14 && native.cold_unwind.depth_leave < code.Len())
        Assert(!masm.HasScriptConstant(stored, value, masm.Width.W64))

        base: u64 = 0x10_0000
        shim_table: u64 = base - 0x10_000
        enter_ray: u64 = base + 0x10_000
        reach := masm_x64.Reach(chunk: base, chunk_len: 4096, far: false)
        placed := artifact.Relocate(a, base, shim_table, enter_ray, &reach).Must()
        relocated := placed.Storage()
        Assert(placed.Base() == base && placed.Artifact().Fold().StillPending(&ct))
        Assert(placed.Artifact().Fold().Image().Addr() == fold.Image().Addr())
        Assert(placed.Bytes().Len() == code.Len())
        Assert(relocated.Len() == stored.Len())
        for i in code.Len()..stored.Len() {
            Assert(relocated[i] == stored[i])
        }
        Assert(!masm.HasScriptConstant(relocated, value, masm.Width.W64))
        too_small := masm_x64.Reach(chunk: base, chunk_len: Trunc[u64](code.Len()), far: false)
        Assert(FoldRelocationError(&artifact, a, base, shim_table, enter_ray, &too_small).Must() == layout.CompileErrorKind.Verify)
        Assert(FoldRelocationError(&artifact, a, base, shim_table + 1, enter_ray, &reach).Must() == layout.CompileErrorKind.Verify)
        Assert(FoldRelocationError(&artifact, a, base, base, enter_ray, &reach).Must() == layout.CompileErrorKind.Verify)
        pool_pc := base + Trunc[u64](stored.Len() - 8)
        Assert(FoldRelocationError(&artifact, a, base, shim_table, pool_pc, &reach).Must() == layout.CompileErrorKind.Verify)
        Assert(FoldRelocationError(&artifact, a, base, shim_table, enter_ray + 0x1_0000_0000, &reach).Must() == layout.CompileErrorKind.Reach)
        high_base: u64 = 0xFFFF_FFFF_FFFE_0000
        high_reach := masm_x64.Reach(chunk: high_base, chunk_len: 4096, far: false)
        Assert(FoldRelocationError(&artifact, a, high_base, high_base - 0x1_0000, enter_ray, &high_reach).Must() == layout.CompileErrorKind.Reach)
        wrap_chunk := masm_x64.Reach(chunk: high_base, chunk_len: 0x3_0000, far: false)
        Assert(FoldRelocationError(&artifact, a, high_base, high_base - 0x1_0000, high_base + 0x1_0000, &wrap_chunk).Must() == layout.CompileErrorKind.Verify)

        body := native.body
        Assert(bits.ReadU32LE(relocated, body).Must() & 0xFF_FFFF == 0x05_8B48)
        Assert(bits.ReadU32LE(relocated, body + 7).Must() & 0xFF_FFFF == 0x05_3348)
        masked_at := FoldPoolTarget(relocated, body).Must()
        key_at := FoldPoolTarget(relocated, body + 7).Must()
        Assert(masked_at >= code.Len() && key_at >= code.Len() && masked_at != key_at)
        Assert(masked_at % 8 == 0 && key_at % 8 == 0)
        masked := bits.ReadU64LE(relocated, masked_at).Must()
        key := bits.ReadU64LE(relocated, key_at).Must()
        var message: [8]u8 = [76, 72, 70, 1, 0, 0, 0, 0]
        Assert(bits.WriteU32LE(mut message[..], 4, slot.Index()))
        Assert(key != prior && key == hash.Sip13Bytes64(message[..], seed))
        prior = key
        Assert((masked ^ key) == value)
        listing := masm_x64.Disassemble(sys, relocated[body..native.return_jump], false).Must()
        if listing.found {
            lines := masm_x64.Instructions(a, listing.text).Must()
            Assert(lines.Len() == 2)
            Assert(lines.Items()[0].StartsWith("mov\trax, qword ptr [rip + ") && lines.Items()[1].StartsWith("xor\trax, qword ptr [rip + "))
        } else {
            Assert(!masm_x64.ObjdumpRequired(sys))
        }

        maps := stack.StackMaps.Of(fold.MapWords())
        Assert(maps.Count() == 4)
        for r in native.Relocs() {
            disp := bits.ReadU32LE(relocated, int(r.at)).Must()
            end := r.at + 4
            if r.kind == masm_x64.RelocKind.Imm32CodeObject {
                descriptor := masm.Descriptor(layout.FrameKindHelios, slot.Index()).Must()
                Assert(disp == (if int(end) == native.frame.descriptor { descriptor } else { slot.Index() }))
                continue
            }
            Assert(int(end) < placed.Bytes().Len())
            target := base + u64(end) +% Trunc[u64](i64(Trunc[i32](disp)))
            if r.kind == masm_x64.RelocKind.ShimSlot {
                Assert(target == shim_table + 8 * u64(r.arg))
                map := maps.Lookup(end).Must()
                Assert(map.Len() == 1 && map.Slot(0).tagged && map.Slot(0).rbp_offset == i64(layout.HeliosClosure))
            } else {
                Assert(r.kind == masm_x64.RelocKind.SharedStub && target == enter_ray)
            }
        }
        Assert(ct.CancelPreparedCodeObjectReservation(&slot) && !fold.StillPending(&ct))
        Assert(FoldRelocationError(&artifact, a, base, shim_table, enter_ray, &reach).Must() == layout.CompileErrorKind.Verify)
        Assert(!placed.Artifact().Fold().StillPending(&ct))
    }
    // A patched displacement can complete an unaligned clear word across the call's prefix.
    input := Trunc[i32](validate_prefix) - 1
    source := a.Fmt("'use strict'; function fold() {{ return {input} + 1 }}", (input: input)).Must()
    collision := glint.DrvVerifiedFunction(a, source).Must()
    collision_fn := lumen.MakeFunction(mut ct, &alloc, a, &collision).Must()
    FoldPublish(a, &cap, &ct, collision_fn).Must()
    slot := ct.ReservePreparedCodeObject(trusted.CodeKindHeliosFn).Must()
    artifact := helios_x64.CompileBlindedHeliosFold(a, &ct, collision_fn, &slot, seed).Must()
    native := artifact.Fold().Native()
    ret := native.validate_return
    Assert(bits.ReadU32LE(native.Bytes(), ret - 8).Must() == validate_prefix)
    relocated_base := 0x10_0000 + ((0 -% Trunc[u64](ret)) & 7)
    shim_table := relocated_base + Trunc[u64](ret) - 0x7_0000 - 8 * u64(masm.ShimId.Validate.Slot())
    reach := masm_x64.Reach(chunk: relocated_base, chunk_len: 4096, far: false)
    _ = artifact.Relocate(a, relocated_base, shim_table + 8, 0x11_0000, &reach).Must()
    Assert(FoldRelocationError(&artifact, a, relocated_base, shim_table, 0x11_0000, &reach).Must() == layout.CompileErrorKind.Verify)
    Assert(ct.CancelPreparedCodeObjectReservation(&slot))
    Assert(ct.FreeImages(&alloc) == 2)
    ct.ReleaseWithVerifyCap(cap)
    Assert(alloc.Release().leaked_blocks == 0)
    pool.Close()
    Assert(space.Teardown(mut reservations) == 0)
}
