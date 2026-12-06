// Why: Staged first-Helios execution needs a minimal shim table exposing only the five shims reachable from the blinded fold and EnterRay.
// What: BuildFirstHeliosShimTable and NewFirstHeliosInstaller.
// How: Selects only Interrupt, StackRangeError, DepthRangeError, Validate, and RunRay from the shared shim table and creates a fresh-page CodeInstaller.

import layout
import masm

// Restricted shim table for the private first-Helios installer after proving the artifact and stub closure.
// It is not a complete region table. Every other slot stays zero, including TierCheck and CallNative.
BuildFirstHeliosShimTable(): layout.CompileError![masm.ShimCount]u64 {
    var addrs: [masm.ShimCount]u64 = [0; masm.ShimCount]
    intr: EntShimOne = FirstHeliosLiveInterrupt
    range: EntShimOne = FirstHeliosLiveRange
    val: EntShimOne = FirstHeliosLiveValidate
    ray: EntShimTwo = FirstHeliosLiveRunRay
    addrs[masm.ShimId.Interrupt.Slot()] = EntBodyAddr(&intr)
    addrs[masm.ShimId.StackRangeError.Slot()] = EntBodyAddr(&range)
    addrs[masm.ShimId.DepthRangeError.Slot()] = EntBodyAddr(&range)
    addrs[masm.ShimId.Validate.Slot()] = EntBodyAddr(&val)
    addrs[masm.ShimId.RunRay.Slot()] = EntBodyAddr(&ray)
    return try FirstHeliosSelectShims(&addrs)
}

FirstHeliosSelectShims(addrs: &[masm.ShimCount]u64): layout.CompileError![masm.ShimCount]u64 {
    var selected: [masm.ShimCount]u64 = [0; masm.ShimCount]
    for id in FirstHeliosShimIds {
        slot := id.Slot()
        addr := (*addrs)[slot]
        if addr == 0 {
            fail layout.CompileError.Internal()
        }
        selected[slot] = addr
    }
    return selected
}

NewFirstHeliosInstaller(a: &Alloc): layout.CompileError!CodeInstaller from a {
    shims := try BuildFirstHeliosShimTable()
    var inst := CodeInstaller.NewFresh(a, 1) else err { fail InstSpaceError(err) }
    onerr inst.Release()
    try inst.SetShims(shims[..])
    return inst
}
