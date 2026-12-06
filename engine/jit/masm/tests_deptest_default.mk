// Why: Verifies `StageHeliosRayDeps` and `StageHeliosRayDepsBody` handle valid, unvalidated, and invalid dependency bytes, reload moved closures, and detour to `EnterRay`.
// What: Fixture helpers (`DepDefaultTestMach`, `DepDefaultTestArgs`, `DepDefaultTestRay`, `DepDefaultRefused`) and tests for default-entry dependency validation, moving-GC interrupts, encodings, and refusals.
// How: Executes staged Helios default-entry code in `CallMach` while simulating GC relocation of the closure and realm dependency table updates between shims.

import layout
import oct_heap.word
import oct_object.protector
DepDefaultTestMach(a: &Arena, state: u8, closure: u64): OutOfMemory!CallMach from a {
    var m := try HeliosColdTestMach(a, 0, 0, 10, closure)
    m.Put(CallAt(CallCx, layout.CxRealm), DeptestRealm)
    m.Put(CallAt(DeptestRealm, layout.RealmDepsBase), DeptestDeps)
    m.Store(DeptestDeps + u64(DeptestIndex), u64(state), 1)
    return m
}

DepDefaultTestArgs(m: &CallMach, closure: u64): bool {
    return m.cpu.r[3] == HeliosColdTestFrame && m.Word(CallAt(CallCx, layout.CxLumenFp)) == HeliosColdTestFpOff &&
        m.Word(CallAt(CallCx, layout.CxVmSp)) == HeliosColdTestVmSp &&
        m.Word(CallAt(HeliosColdTestFrame, layout.LumenCallerVmSp)) == CallCallerFp &&
        m.Word(CallAt(HeliosColdTestFrame, layout.LumenCodeRecord)) == HeliosColdTestTag &&
        m.Word(CallAt(HeliosColdTestFrame, layout.LumenReturnState)) == 19 &&
        m.Word(CallAt(HeliosColdTestFrame, layout.LumenArgc)) == 1 &&
        m.Word(CallAt(HeliosColdTestFrame, layout.LumenCallerRealm)) == CallRealm &&
        m.Word(CallAt(HeliosColdTestFrame, layout.LumenCallee)) == closure &&
        m.Word(CallAt(HeliosColdTestFrame, layout.LumenNewTarget)) == word.Undefined &&
        m.Word(CallAt(HeliosColdTestFrame, layout.LumenThis)) == word.False &&
        m.Word(CallAt(HeliosColdTestFrame, layout.LumenArgs)) == word.Null &&
        m.Word(CallAt(HeliosColdTestFrame, layout.LumenArgs + layout.LumenCellBytes)) == 0xFEED
}

DepDefaultTestRay(m: &CallMach, jump: int, closure: u64): bool {
    return m.stop == CallStop.Stop && m.at == jump && m.cpu.r[5] == CallCallerRbp &&
        m.cpu.r[4] == CallRbp + u64(layout.FrameWordBytes) && m.Word(m.cpu.r[4]) == CallReturnAddr &&
        m.Load(CallAt(CallCx, layout.CxJsDepth), 4) == u64(HeliosColdTestDepth) && DepDefaultTestArgs(m, closure)
}

test "HX20 default J44: valid reaches homes, invalid and unknown reuse the args-only Ray frame" (sys: &System) {
    a := sys.arena
    b := try StageHeliosRayDeps(a, DeptestIndex, CallFrameSize, true, false)
    bytes := b.Bytes()
    closure := word.EncodeObject(7).Must()
    var good := try DepDefaultTestMach(a, protector.DepValid, closure)
    good.Run(bytes, 0, b.body)
    Assert(good.stop == CallStop.Stop && good.at == b.body && HeliosColdTestRoots(&good, closure))
    Assert(good.Load(CallAt(CallCx, layout.CxJsDepth), 4) == u64(HeliosColdTestDepth + 1))
    good.Run(bytes, b.body, -1)
    Assert(CallLeft(&good, closure) && good.Load(CallAt(CallCx, layout.CxJsDepth), 4) == u64(HeliosColdTestDepth))
    for state in [protector.DepInvalid, 3, 255] {
        var m := try DepDefaultTestMach(a, state, closure)
        m.Run(bytes, 0, b.detour_jump)
        Assert(DepDefaultTestRay(&m, b.detour_jump, closure))
        Assert(m.Word(CallAt(CallRbp, layout.HeliosClosure)) == 0)
    }
}

test "HX20 default J44: Validate roots then tests sentinels before a renewed realm lookup" (sys: &System) {
    a := sys.arena
    b := try StageHeliosRayDeps(a, DeptestIndex, CallFrameSize, true, false)
    bytes := b.Bytes()
    closure := word.EncodeObject(7).Must()
    moved := word.EncodeObject(9).Must()
    depth := Trunc[u64](layout.FrameWordBytes + CallFrameSize)
    for reply in [word.Exc, word.Term] {
        var m := try DepDefaultTestMach(a, protector.DepUnvalidated, closure)
        m.Run(bytes, 0, b.body)
        Assert(HeliosColdTestAtCall(&m, b.validate_return, depth, closure))
        HeliosColdTestMove(mut m, moved)
        // A reread would reach outside the emulator's memory. The sentinel must take the epilogue first.
        m.Put(CallAt(CallCx, layout.CxRealm), 0)
        m.Resume(bytes, reply, b.body)
        Assert(CallLeft(&m, reply) && DepDefaultTestArgs(&m, moved))
        Assert(m.Load(CallAt(CallCx, layout.CxJsDepth), 4) == u64(HeliosColdTestDepth))
    }
    for state in [protector.DepValid, protector.DepInvalid, protector.DepUnvalidated, 255] {
        var m := try DepDefaultTestMach(a, protector.DepUnvalidated, closure)
        m.Run(bytes, 0, b.body)
        Assert(HeliosColdTestAtCall(&m, b.validate_return, depth, closure))
        HeliosColdTestMove(mut m, moved)
        // Give the renewed test a different realm and base. The old byte stays UNVALIDATED.
        new_realm := DeptestRealm + 0x200
        new_deps := DeptestDeps + 0x200
        m.Put(CallAt(CallCx, layout.CxRealm), new_realm)
        m.Put(CallAt(new_realm, layout.RealmDepsBase), new_deps)
        m.Store(new_deps + u64(DeptestIndex), u64(state), 1)
        // Deliberately leave a stale native copy to prove the hot path reloads from Lumen.
        m.Put(CallAt(CallRbp, layout.HeliosClosure), closure)
        m.Resume(bytes, 0, if state == protector.DepValid { b.body } else { b.detour_jump })
        if state == protector.DepValid {
            Assert(m.stop == CallStop.Stop && m.at == b.body && HeliosColdTestRoots(&m, moved))
            m.Run(bytes, b.body, -1)
            Assert(CallLeft(&m, moved) && m.Load(CallAt(CallCx, layout.CxJsDepth), 4) == u64(HeliosColdTestDepth))
        } else {
            Assert(DepDefaultTestRay(&m, b.detour_jump, moved))
        }
    }
}

test "HX20 default J44: moving Interrupt rejoins in the current realm before a separate moving Validate" (sys: &System) {
    a := sys.arena
    b := try StageHeliosRayDeps(a, DeptestIndex, CallFrameSize, true, false)
    bytes := b.Bytes()
    closure := word.EncodeObject(7).Must()
    after_interrupt := word.EncodeObject(9).Must()
    after_validate := word.EncodeObject(11).Must()
    depth := Trunc[u64](layout.FrameWordBytes + CallFrameSize)
    var m := try DepDefaultTestMach(a, protector.DepInvalid, closure)
    m.Put(CallAt(CallCx, layout.CxNativeLimit), 0xFFFF_FFFF_FFFF_FFFF)
    m.Put(CallAt(CallCx, layout.CxStackLimit), CallRbp - depth)
    m.Run(bytes, 0, b.body)
    Assert(HeliosColdTestAtCall(&m, b.cold_returns[0], 64, closure))
    HeliosColdTestMove(mut m, after_interrupt)
    new_realm := DeptestRealm + 0x200
    new_deps := DeptestDeps + 0x200
    m.Put(CallAt(CallCx, layout.CxRealm), new_realm)
    m.Put(CallAt(new_realm, layout.RealmDepsBase), new_deps)
    m.Store(new_deps + u64(DeptestIndex), u64(protector.DepUnvalidated), 1)
    m.Resume(bytes, u64(InterruptContinue), b.body)
    Assert(HeliosColdTestAtCall(&m, b.validate_return, depth, after_interrupt))
    HeliosColdTestMove(mut m, after_validate)
    m.Store(new_deps + u64(DeptestIndex), u64(protector.DepValid), 1)
    m.Resume(bytes, 0, b.body)
    Assert(m.stop == CallStop.Stop && m.at == b.body && HeliosColdTestRoots(&m, after_validate))
    m.Run(bytes, b.body, -1)
    Assert(CallLeft(&m, after_validate) && m.Load(CallAt(CallCx, layout.CxJsDepth), 4) == u64(HeliosColdTestDepth))
}

test "HX20 default J44: exact sentinel and detour encodings (llvm-objdump)" (sys: &System) {
    b := try StageHeliosRayDeps(sys.arena, DeptestIndex, CallFrameSize, true, false)
    bytes := b.Bytes()
    after := b.validate_return
    Assert(HasBytes(bytes, after - 6, b"\xFF\x15"))
    Assert(HasBytes(bytes, after, b"\x48\x83\xF8\xFE\x0F\x83"))
    Assert(b.slow < after && after < b.detour && b.detour_jump < b.cold_unwind.limit_start)
    Assert(HasBytes(bytes, b.slow, b"\x80\xB8\x09\x00\x00\x00\x00"))
    Assert(HasBytes(bytes, b.detour_jump, b"\xE9"))
    cmp := try CallListing(sys, bytes, after, after + 4)
    if lines := cmp {
        Assert(SameListing(sys, lines.Items(), ["cmp\trax, -0x2"][..]))
    }
    // Skip only the sentinel compare and JAE, then check both dependent loads and the renewed compare.
    got := try CallListing(sys, bytes, after + 10, b.detour)
    if lines := got {
        a := sys.arena
        Assert(lines.Len() == 5)
        want := [
            try a.Fmt("mov\trax, {m}", (m: try CallQword(a, "r15", layout.CxRealm))),
            try a.Fmt("mov\trax, {m}", (m: try CallQword(a, "rax", layout.RealmDepsBase))),
            "cmp\tbyte ptr [rax + 0x9], 0x1",
        ]
        Assert(SameListing(sys, lines.Items()[..3], want[..]))
    }
    detour := try CallListing(sys, bytes, b.detour, b.detour_jump)
    if lines := detour {
        Assert(SameListing(sys, lines.Items(), ["dec\tdword ptr [r15 + 0x20]", "lea\trsp, [rbp]", "pop\trbp"][..]))
    }
}

DepDefaultRefused(a: &Arena, index: u32, size: int, ray: bool): bool {
    _ = StageHeliosRayDeps(a, index, size, ray, false) else { return true }
    return false
}

test "HX20 default J44 refuses other baselines, overlap, misalignment and an unencodable index" (sys: &System) {
    a := sys.arena
    Assert(DepDefaultRefused(a, DeptestIndex, CallFrameSize, false))
    Assert(DepDefaultRefused(a, DeptestIndex, 40, true))
    Assert(DepDefaultRefused(a, DeptestIndex, 48, true))
    Assert(DepDefaultRefused(a, layout.DescriptorIndexMask + 1, CallFrameSize, true))
}
