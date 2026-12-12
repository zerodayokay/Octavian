import layout
import masm
import masm_x64

const EhTestStart: u64 = 0x7F12_3456_7000
const EhTestLen: int = 200
// The CIE, the 24-byte FDE header, then the FDE's call frame instructions.
const EhTestOpsAt: int = 44

EhTestU32(b: []u8, at: int): u32 {
    return u32(b[at]) | (u32(b[at + 1]) << 8) | (u32(b[at + 2]) << 16) | (u32(b[at + 3]) << 24)
}

EhTestU64(b: []u8, at: int): u64 {
    return u64(EhTestU32(b, at)) | (u64(EhTestU32(b, at + 4)) << 32)
}

// The unwind ends of a real Glint frame, or none if its code does not assemble.
EhTestFrameEnds(a: &Arena): ?masm.FrameUnwind {
    var code := masm_x64.Asm.New(a)
    var frame := masm.Frame.New(layout.FrameKindGlint)
    frame.Prologue(mut code, 1, 8)
    frame.Tail(mut code)
    code.enc.Finish() else { return none }
    return some(frame.Win64Unwind())
}

test "eh_frame: the shared JS frame FDE carries the Wasm (push rbp, mov rbp rsp) CFA program" (sys: &System) {
    ends := EhTestFrameEnds(sys.arena) else {
        Assert(false)
        return
    }
    Assert(ends.push_rbp == 1 && ends.set_rbp == 4)
    var buf: [FirstUnwindPrefixBytes]u8 = [0xCC; FirstUnwindPrefixBytes]
    n := EhWriteFrameTable(mut buf, EhTestStart, EhTestLen, ends) else {
        Assert(false)
        return
    }
    // CIE 20 + FDE 32 + terminator 4, every record 4-aligned.
    Assert(n == 56)
    wasm := BuildWasmLinuxEhFramePrefix(EhTestStart, Trunc[u32](EhTestLen))
    for i in 0..20 {
        Assert(buf[i] == wasm[i])
    }
    Assert(EhTestU32(&buf, 20) == 28 && EhTestU32(&buf, 24) == 24)
    Assert(EhTestU64(&buf, 28) == EhTestStart && EhTestU64(&buf, 36) == Cast[u64](EhTestLen))
    // advance 1; def_cfa_offset 16; rbp at cfa-16; advance 3; def_cfa_register rbp.
    for i in EhTestOpsAt..EhTestOpsAt + 8 {
        Assert(buf[i] == wasm[i])
    }
    Assert(EhTestU32(&buf, 52) == 0)
    // Bytes after the table are untouched.
    Assert(buf[56] == 0xCC)
}

test "eh_frame: the SysV route-3 entry FDE keeps an rsp-based CFA and records the six SysV saves" (sys: &System) {
    var code := masm_x64.Asm.New(sys.arena)
    ends := masm.Frame.EntryRouteSysVUnwind(mut code)
    try code.enc.Finish()
    Assert(EhEntrySysVOk(ends))
    Assert(ends.stack_bytes == layout.EntrySysVBytes + layout.FrameWordBytes)
    var buf: [FirstUnwindPrefixBytes]u8 = [0; FirstUnwindPrefixBytes]
    n := EhWriteEntryTable(mut buf, EhTestStart, code.enc.CodeLen(), ends) else {
        Assert(false)
        return
    }
    Assert(n % 4 == 0 && EhTestU32(&buf, n - 4) == 0)
    Assert(EhTestU32(&buf, 24) == 24 && EhTestU64(&buf, 28) == EhTestStart)
    Assert(EhTestU64(&buf, 36) == Cast[u64](code.enc.CodeLen()))
    cfa := ends.stack_bytes + 8
    Assert(cfa == 128)
    var at := EhTestOpsAt
    // advance to the allocation, then def_cfa_offset 128 as a two-byte ULEB.
    Assert(int(buf[at]) == 0x40 + ends.allocation)
    Assert(buf[at + 1] == 0x0E && buf[at + 2] == 0x80 && buf[at + 3] == 0x01)
    at += 4
    regs := [3, 6, 0, 0, 12, 13, 14, 15]
    slots := [layout.EntrySysVRbx, layout.EntrySysVRbp, 0, 0, layout.EntrySysVR12, layout.EntrySysVR13,
        layout.EntrySysVR14, layout.EntrySysVR15]
    var loc := ends.allocation
    var saves := 0
    for k in 0..8 {
        if ends.gpr[k] == 0 {
            Assert(k == 2 || k == 3)
            continue
        }
        Assert(int(buf[at]) == 0x40 + (ends.gpr[k] - loc))
        Assert(int(buf[at + 1]) == 0x80 + regs[k])
        Assert(int(buf[at + 2]) == (cfa - slots[k]) / 8)
        loc = ends.gpr[k]
        at += 3
        saves += 1
    }
    Assert(saves == 6)
    // The FDE ends after the saves, padded with DW_CFA_nop up to its length.
    fde_end := 20 + 4 + int(EhTestU32(&buf, 20))
    Assert(fde_end == n - 4)
    for i in at..fde_end {
        Assert(buf[i] == 0)
    }
}

test "eh_frame: two FDEs share one CIE and invalid frames, Win64 entries and overflow fail closed" (sys: &System) {
    ends := EhTestFrameEnds(sys.arena) else {
        Assert(false)
        return
    }
    var t := EhFrameTable.New()
    t.Frame(EhTestStart, 100, ends)
    t.Frame(EhTestStart + 100, 60, ends)
    Assert(t.Finish())
    b := t.Bytes()
    Assert(b.Len() == 20 + 32 + 32 + 4)
    // Each CIE pointer is the distance from its own field back to offset 0.
    Assert(EhTestU32(b, 24) == 24 && EhTestU32(b, 56) == 56)
    Assert(EhTestU64(b, 60) == EhTestStart + 100 && EhTestU64(b, 68) == 60)

    var short: [FirstUnwindPrefixBytes]u8 = [0; FirstUnwindPrefixBytes]
    bad := masm.FrameUnwind(stack_bytes: 8, push_rbp: 0, set_rbp: 4, descriptor: 9, allocation: 28)
    Assert(EhWriteFrameTable(mut short, EhTestStart, EhTestLen, bad).IsNone())
    Assert(EhWriteFrameTable(mut short, EhTestStart, ends.set_rbp, ends).IsNone())
    Assert(EhWriteFrameTable(mut short[0..40], EhTestStart, EhTestLen, ends).IsNone())

    var win := masm_x64.Asm.New(sys.arena)
    win_ends := masm.Frame.EntryRouteWin64Unwind(mut win)
    try win.enc.Finish()
    Assert(!EhEntrySysVOk(win_ends))
    Assert(EhWriteEntryTable(mut short, EhTestStart, win.enc.CodeLen(), win_ends).IsNone())

    var sysv := masm_x64.Asm.New(sys.arena)
    sysv_ends := masm.Frame.EntryRouteSysVUnwind(mut sysv)
    try sysv.enc.Finish()
    var full := EhFrameTable.New()
    for i in 0..3 {
        full.EntrySysV(EhTestStart + Cast[u64](i) * 0x1000, sysv.enc.CodeLen(), sysv_ends)
    }
    Assert(!full.Finish())
}
