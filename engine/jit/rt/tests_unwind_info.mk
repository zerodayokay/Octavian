// Why: Win64 UNWIND_INFO and RUNTIME_FUNCTION builders need unit tests covering alignment, stack-allocation encodings, and entry save slots.
// What: Tests for InstallShimTableOffset invariance, BuildFrameUnwind ranges, and BuildEntryUnwind / BuildUnwindFunction encodings.
// How: Encodes small/large stack allocations and nonvolatile saves across boundary frame sizes and asserts exact serialized byte patterns.

import layout
import masm
import masm_x64

test "J04's layout alias keeps the previously installed region shim table at byte 64" {
    Assert(InstallShimTableOffset == layout.RegionShimTableOffset && InstallShimTableOffset == 64)
}

UnwTestEqual(got: []u8, want: []u8): bool {
    if got.Len() != want.Len() {
        return false
    }
    for i in 0..got.Len() {
        if got[i] != want[i] {
            return false
        }
    }
    return true
}
test "Win64 unwind templates cover the full supported shared-frame range and allocation encodings" (sys: &System) {
    for c in [
        (size: 8, op: 0x02, slots: 4, allocation: 28, extra: [0, 0, 0, 0]),
        (size: 24, op: 0x22, slots: 4, allocation: 28, extra: [0, 0, 0, 0]),
        (size: 136, op: 0x01, slots: 5, allocation: 34, extra: [17, 0, 0, 0]),
        (size: 4088, op: 0x01, slots: 5, allocation: 34, extra: [255, 1, 0, 0]),
        (size: 4104, op: 0x01, slots: 5, allocation: 75, extra: [1, 2, 0, 0]),
        (size: 65544, op: 0x01, slots: 5, allocation: 75, extra: [1, 32, 0, 0]),
        (size: 524296, op: 0x11, slots: 6, allocation: 75, extra: [8, 0, 8, 0]),
        (size: 0x7FFF_FFE8, op: 0x11, slots: 6, allocation: 75, extra: [232, 255, 255, 127]),
    ] {
        var code := masm_x64.Asm.New(sys.arena)
        var frame := masm.Frame.New(layout.FrameKindGlint)
        frame.Prologue(mut code, 1, c.size)
        frame.Tail(mut code)
        try code.enc.Finish()
        ends := frame.Win64Unwind()
        data := BuildFrameUnwind(ends) else {
            Assert(false)
            return
        }
        blob := data.Bytes()
        Assert(ends.stack_bytes == c.size && ends.allocation == c.allocation)
        Assert(blob[0] == 1 && int(blob[1]) == ends.allocation && int(blob[2]) == c.slots && blob[3] == 5)
        Assert(int(blob[4]) == ends.allocation && int(blob[5]) == c.op)
        extra := 2 * (c.slots - 4)
        for i in 0..extra {
            Assert(int(blob[6 + i]) == c.extra[i])
        }
        Assert(UnwTestEqual(blob[6 + extra..12 + extra], b"\x09\x02\x04\x03\x01\x50"))
        Assert(blob.Len() % 4 == 0)
        if c.slots % 2 != 0 {
            Assert(UnwTestEqual(blob[blob.Len() - 2..], b"\x00\x00"))
        }

        // The runtime row is made only for a bounded code extent and a complete, disjoint template.
        row := BuildUnwindFunction(65536, 4096, 4096 + Trunc[u32](code.enc.CodeLen()), 128, &data) else {
            Assert(false)
            return
        }
        Assert(row[0] == 0 && row[1] == 16 && row[8] == 128)
        Assert(BuildUnwindFunction(65536, 4096, 8192, 4096, &data).IsNone())
        Assert(BuildUnwindFunction(65536, 4096, 8192, 129, &data).IsNone())
        Assert(BuildUnwindFunction(65536, 4096, 8192, 65532, &data).IsNone())
        Assert(BuildUnwindFunction(65536, 4096, 4097, 128, &data).IsNone())
        Assert(BuildUnwindFunction(65536, 4096, 65537, 128, &data).IsNone())
    }

    Assert(BuildFrameUnwind(masm.FrameUnwind(stack_bytes: 8, push_rbp: 1, set_rbp: 4, descriptor: 9, allocation: 256)).IsNone())
    Assert(BuildFrameUnwind(masm.FrameUnwind(stack_bytes: 8, push_rbp: 1, set_rbp: 4, descriptor: 4, allocation: 28)).IsNone())
    Assert(BuildFrameUnwind(masm.FrameUnwind(stack_bytes: 0, push_rbp: 1, set_rbp: 4, descriptor: 9, allocation: 28)).IsNone())
}

test "Win64 unwind entry template records all nonvolatile saves and fixed allocation" (sys: &System) {
    var code := masm_x64.Asm.New(sys.arena)
    ends := masm.Frame.EntryRouteWin64Unwind(mut code)
    try code.enc.Finish()
    data := BuildEntryUnwind(ends) else {
        Assert(false)
        return
    }
    blob := data.Bytes()
    Assert(UnwTestEqual(blob, b"\x01\x9a\x26\x00\x9a\xf8\x13\x00\x90\xe8\x12\x00\x86\xd8\x11\x00\x7c\xc8\x10\x00\x72\xb8\x0f\x00\x68\xa8\x0e\x00\x5e\x98\x0d\x00\x54\x88\x0c\x00\x4a\x78\x0b\x00\x41\x68\x0a\x00\x38\xf4\x12\x00\x30\xe4\x11\x00\x28\xd4\x10\x00\x20\xc4\x0f\x00\x1b\x64\x0e\x00\x16\x74\x0d\x00\x11\x54\x0c\x00\x0c\x34\x0b\x00\x07\x01\x29\x00"))
    Assert(blob.Len() == 80 && blob[0] == 1 && int(blob[1]) == ends.xmm[9] && blob[2] == 38 && blob[3] == 0)
    for i in 0..10 {
        k := 9 - i
        at := 4 + 4 * i
        Assert(int(blob[at]) == ends.xmm[k])
        Assert(int(blob[at + 1]) == (k + 6) * 16 + 8)
        Assert(int(blob[at + 2]) == (masm.ShimShadowBytes + layout.EntryWin64Xmm6) / 16 + k)
        Assert(blob[at + 3] == 0)
    }
    regs := [15, 14, 13, 12, 6, 7, 5, 3]
    for i in 0..8 {
        at := 44 + 4 * i
        Assert(int(blob[at]) == ends.gpr[7 - i])
        Assert(int(blob[at + 1]) == regs[i] * 16 + 4)
        Assert(int(blob[at + 2]) == (masm.ShimShadowBytes + layout.EntryWin64Rbx) / 8 + 7 - i)
        Assert(blob[at + 3] == 0)
    }
    Assert(UnwTestEqual(blob[76..], b"\x07\x01\x29\x00"))
}
