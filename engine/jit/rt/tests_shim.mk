// Why: Live JIT shim dispatch needs unit tests verifying per-activation Env resolution and fixed shim-table slot bindings.
// What: Tests for EntWithEnv/EntDispatchEnv Env lookup and ShimBodyTable slot preservation.
// How: Binds synthetic Cx/Env frame records and asserts every required shim slot resolves to its expected non-zero function pointer.

import layout
import oct_heap.cx
import oct_heap.stack
import masm
import std.raw

test "entry record supplies the per-activation Env address to shims (L-424)" {
    outer := stack.EntryRecord(caller_vm_sp: 0, prev_entry_top: 0, prev_exit_fp: 0, prev_exit_pc: 0,
        caller_realm: 0, start_rbp: 0, env: 0x100)
    outer_addr := raw.Addr(raw.Of(&outer))
    inner := stack.EntryRecord(caller_vm_sp: 0, prev_entry_top: u64(outer_addr), prev_exit_fp: 0, prev_exit_pc: 0,
        caller_realm: 0, start_rbp: 0, env: 0x200)
    var c := cx.NewCx()
    c.entry_top = raw.Addr(raw.Of(&inner))
    Assert(layout.EntryEnv == 48)
    Assert(EntEnvAddr(raw.Addr(raw.Of(&c))) == 0x200)
    c.entry_top = outer_addr
    Assert(EntEnvAddr(raw.Addr(raw.Of(&c))) == 0x100)
}

EntFixtureShim(cx_addr: uint, n: u64): u64 {
    return u64(cx_addr) +% n
}

test "shim slots preserve the fixed ids and scalar function addresses (J13, P-REVPUN)" {
    addrs := ShimBodyTable()
    intr: EntShimOne = EntInterrupt
    range: EntShimOne = EntRange
    frame: EntShimTwo = EntFramePush
    bar: EntShimBarrier = EntBarrierSlow
    generic: EntShimThree = EntGenericOp
    Assert(EntBodyAddr(&intr) != 0 && addrs[masm.ShimId.Interrupt.Slot()] == EntBodyAddr(&intr))
    Assert(EntBodyAddr(&range) != 0 && addrs[masm.ShimId.StackRangeError.Slot()] == EntBodyAddr(&range))
    Assert(addrs[masm.ShimId.DepthRangeError.Slot()] == addrs[masm.ShimId.StackRangeError.Slot()])
    Assert(EntBodyAddr(&frame) != 0 && addrs[masm.ShimId.FramePush.Slot()] == EntBodyAddr(&frame))
    Assert(EntBodyAddr(&bar) != 0 && addrs[masm.ShimId.BarrierSlow.Slot()] == EntBodyAddr(&bar))
    Assert(EntBodyAddr(&generic) != 0 && addrs[masm.ShimId.GenericOp.Slot()] == EntBodyAddr(&generic))
    f: EntShimTwo = EntFixtureShim
    addr := EntBodyAddr(&f)
    var call := f
    unsafe "invariant: addr names the live Mk function EntFixtureShim of signature EntShimTwo; established by the typed binding and P-REVPUN above" {
        call = raw.FnFromAddr[EntShimTwo](Cast[uint](addr))
    }
    Assert(call(13, 29) == 42)
}
