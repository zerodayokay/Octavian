// Why: verifies `VmStack` reservation-size offset masking, incremental non-power-of-two commits, and `ComputeScanRange` saturation.
// What: tests for `VmStack.MaskByteOffset`, `VmStack.CommitNextBlock`, `LumenFrameHeader`, and `ComputeScanRange`.
// How: commits 32 KiB increments on a 128 KiB stack and verifies `ScanRange` counts when `argc` is below, equal to, or above `A`.

import trusted
import word

test "vm stack reservation-size masking (L-297) and block-by-block commit (CT1.7, L-295)" {
    Assert(Layer() >= 6)

    // Reserve 128 KiB (power of two), commit 64 KiB initially.
    var st := VmStack.New(131_072, 65_536) else {
        Assert(false)
        return
    }
    defer st.Release()

    Assert(st.ReserveBytes() == 131_072)
    Assert(st.CommittedBytes() == 65_536)
    Assert(st.VmLimit(4096) == 61_440)
    Assert(st.VmLimit(100_000) == 0)
    Assert(st.Base() != 0)

    // Write cell at byte offset 16 (cell 2).
    st.WriteCell(16, 0x1122_3344_5566_7788)
    Assert(st.ReadCell(16) == 0x1122_3344_5566_7788)

    // Offsets mask modulo reserve_bytes (131_072), NOT committed_bytes (65_536).
    // 131_072 + 16 wraps to committed offset 16; unaligned 131_072 + 21 masks down to 16.
    Assert(st.MaskByteOffset(131_072 +% 16) == 16)
    Assert(st.ReadCell(131_072 +% 16) == 0x1122_3344_5566_7788)
    Assert(st.MaskByteOffset(131_072 +% 21) == 16)
    Assert(st.ReadCell(131_072 +% 21) == 0x1122_3344_5566_7788)

    // Uncommitted offset 65_536 + 16 stays in [65_536, 131_072) instead of silently aliasing onto frame 0!
    Assert(st.MaskByteOffset(65_536 +% 16) == 65_552)

    // Unified register access: reg 0 = cell 7 (this), reg 1 = cell 8 (arg 0).
    st.WriteReg(256, 0, word.True)
    st.WriteReg(256, 1, word.Null)
    Assert(st.ReadFrameCell(256, CellThis) == word.True)
    Assert(st.ReadFrameCell(256, CellArgsBase) == word.Null)
    Assert(st.ReadReg(256, 0) == word.True)
    Assert(st.ReadReg(256, 1) == word.Null)

    // Commit block-by-block (32 KiB -> 96 KiB non-power-of-two, then +32 KiB -> 128 KiB).
    c1 := st.CommitNextBlock(32_768) else {
        Assert(false)
        return
    }
    Assert(c1 == 98_304 && st.CommittedBytes() == 98_304)
    st.WriteCell(65_536 +% 16, 0xAAAA_BBBB_CCCC_DDDD)
    Assert(st.ReadCell(65_536 +% 16) == 0xAAAA_BBBB_CCCC_DDDD)
    Assert(st.ReadCell(16) == 0x1122_3344_5566_7788)

    c2 := st.CommitNextBlock(32_768) else {
        Assert(false)
        return
    }
    Assert(c2 == 131_072 && st.CommittedBytes() == 131_072)

    // At reservation end, further commit returns OutOfMemory, never panics.
    var oom := false
    _ = st.CommitNextBlock(4096) else { oom = true }
    Assert(oom)
    var grow_oom := false
    _ = st.GrowCommit() else { grow_oom = true }
    Assert(grow_oom)

    // Now fully committed: extreme u64 offset wraps cleanly to the last 8-byte cell (131_064).
    Assert(st.MaskByteOffset(0xFFFF_FFFF_FFFF_FFF8) == 131_064)
    st.WriteCell(0xFFFF_FFFF_FFFF_FFF8, 0xDEAD_BEEF_CAFE_0001)
    Assert(st.ReadCell(131_064) == 0xDEAD_BEEF_CAFE_0001)
}

test "lumen frame header read/write, overflow saturation, and CT1.1 scan range for argc < A, == A, > A with args-only set and clear" {
    var ct := trusted.CodeTable.New(256, 16) else {
        Assert(false)
        return
    }
    defer ct.Release()

    // Function with declared arity A = 3 and register count R = 4.
    fn_idx := ct.AllocRayFunction(3, 4) else {
        Assert(false)
        return
    }
    // Code object entry (non-function) to verify ComputeScanRange kind checking.
    co_idx := ct.AllocCodeObject(trusted.CodeKindGlintFn, 0x1000_2000) else {
        Assert(false)
        return
    }
    Assert(LumenFrameBytes(3, 4, 0) == 8 * (8 + 4 + 3))
    Assert(LumenFrameBytes(3, 4, 1) == 8 * (8 + 4 + 3))
    Assert(LumenFrameBytes(3, 4, 3) == 8 * (8 + 4 + 3))
    Assert(LumenFrameBytes(3, 4, 5) == 8 * (8 + 4 + 5))
    // Overflow saturation: huge argc never wraps to 0 or a small frame size.
    Assert(LumenFrameBytes(3, 4, 0x2000_0000_0000_0000 -% 12) == 0xFFFF_FFFF_FFFF_FFFF)
    Assert(LumenFrameBytes(3, 4, 0xFFFF_FFFF_FFFF_FFFF) == 0xFFFF_FFFF_FFFF_FFFF)

    var st := VmStack.New(65_536, 65_536) else {
        Assert(false)
        return
    }
    defer st.Release()

    // Case 0: argc = 0 < A (3), args-only SET -> [5, 8) (3 cells: callee, new_target, this); CLEAR -> [5, 15) (10 cells).
    fp0: u64 = 1024
    st.WriteFrameHeader(fp0, LumenFrameHeader(
        caller_vm_sp: 0,
        code_cell: EncodeLumenCodeCell(fn_idx, true),
        return_state: 10,
        argc: 0,
        caller_realm: 1,
    ))
    sr0_ao := ComputeScanRange(&st, fp0, &ct)
    Assert(!sr0_ao.is_native_marker && sr0_ao.args_only && sr0_ao.first_cell == 5 && sr0_ao.end_cell == 8 && sr0_ao.TracedCount() == 3)
    st.ClearFrameArgsOnly(fp0)
    sr0_full := ComputeScanRange(&st, fp0, &ct)
    Assert(!sr0_full.is_native_marker && !sr0_full.args_only && sr0_full.first_cell == 5 && sr0_full.end_cell == 15 && sr0_full.TracedCount() == 10)

    // Case 1: argc = 1 < A (3), args-only SET -> scans cells 5..=7+1 = [5, 9) (4 cells: callee, new_target, this, arg0).
    fp1: u64 = 0
    hdr1 := LumenFrameHeader(
        caller_vm_sp: 0,
        code_cell: EncodeLumenCodeCell(fn_idx, true),
        return_state: 42,
        argc: 1,
        caller_realm: 7,
    )
    st.WriteFrameHeader(fp1, hdr1)
    read1 := st.ReadFrameHeader(fp1)
    Assert(read1.caller_vm_sp == 0 && read1.return_state == 42 && read1.argc == 1 && read1.caller_realm == 7)
    Assert(DecodeFrameFnIndex(read1.code_cell) == fn_idx)
    Assert(IsArgsOnlyCell(read1.code_cell) && !IsNativeMarkerCell(read1.code_cell))

    sr1_ao := ComputeScanRange(&st, fp1, &ct)
    Assert(!sr1_ao.is_native_marker && sr1_ao.args_only)
    Assert(sr1_ao.first_cell == 5 && sr1_ao.end_cell == 9 && sr1_ao.TracedCount() == 4)

    // Clear args-only -> scans cells 5..=7+R+max(1,3) = 5..=14 -> [5, 15) (10 cells).
    st.ClearFrameArgsOnly(fp1)
    Assert(!IsArgsOnlyCell(st.ReadFrameCell(fp1, CellCodeRecord)))
    sr1_full := ComputeScanRange(&st, fp1, &ct)
    Assert(!sr1_full.is_native_marker && !sr1_full.args_only)
    Assert(sr1_full.first_cell == 5 && sr1_full.end_cell == 15 && sr1_full.TracedCount() == 10)

    // Case 2: argc = 3 == A (3), args-only SET -> scans [5, 11) (6 cells).
    fp2: u64 = 256
    st.WriteFrameHeader(fp2, LumenFrameHeader(
        caller_vm_sp: fp1,
        code_cell: EncodeLumenCodeCell(fn_idx, true),
        return_state: 84,
        argc: 3,
        caller_realm: 7,
    ))
    sr2_ao := ComputeScanRange(&st, fp2, &ct)
    Assert(sr2_ao.args_only && sr2_ao.first_cell == 5 && sr2_ao.end_cell == 11 && sr2_ao.TracedCount() == 6)

    // Clear args-only -> scans [5, 15) (10 cells).
    st.ClearFrameArgsOnly(fp2)
    sr2_full := ComputeScanRange(&st, fp2, &ct)
    Assert(!sr2_full.args_only && sr2_full.first_cell == 5 && sr2_full.end_cell == 15 && sr2_full.TracedCount() == 10)

    // Case 3: argc = 5 > A (3), args-only SET -> scans [5, 13) (8 cells).
    fp3: u64 = 512
    st.WriteFrameHeader(fp3, LumenFrameHeader(
        caller_vm_sp: fp2,
        code_cell: EncodeLumenCodeCell(fn_idx, true),
        return_state: 120,
        argc: 5,
        caller_realm: 9,
    ))
    sr3_ao := ComputeScanRange(&st, fp3, &ct)
    Assert(sr3_ao.args_only && sr3_ao.first_cell == 5 && sr3_ao.end_cell == 13 && sr3_ao.TracedCount() == 8)

    // Clear args-only -> scans cells 5..=7+4+max(5,3) = 5..=16 -> [5, 17) (12 cells, including 2 overflow args).
    st.ClearFrameArgsOnly(fp3)
    sr3_full := ComputeScanRange(&st, fp3, &ct)
    Assert(!sr3_full.args_only && sr3_full.first_cell == 5 && sr3_full.end_cell == 17 && sr3_full.TracedCount() == 12)

    // Case 4: Native marker frame (CT1.2) -> 0 traced cells.
    fp4: u64 = 768
    st.WriteNativeMarker(fp4, fp3, 0x7FFF_1000_2000)
    sr4 := ComputeScanRange(&st, fp4, &ct)
    Assert(sr4.is_native_marker && !sr4.args_only && sr4.TracedCount() == 0)

    // Case 5: Corrupted non-function code-table index and u64-max argc saturate safely without wrapping or panicking.
    fp5: u64 = 1280
    st.WriteFrameHeader(fp5, LumenFrameHeader(
        caller_vm_sp: fp4,
        code_cell: EncodeLumenCodeCell(co_idx, false),
        return_state: 0,
        argc: 2,
        caller_realm: 0,
    ))
    sr5 := ComputeScanRange(&st, fp5, &ct)
    Assert(!sr5.is_native_marker && sr5.first_cell == 5 && sr5.end_cell == 10 && sr5.TracedCount() == 5)

    st.WriteFrameCell(fp5, CellArgc, 0xFFFF_FFFF_FFFF_FFFF)
    sr5_sat := ComputeScanRange(&st, fp5, &ct)
    Assert(sr5_sat.first_cell == 5 && sr5_sat.end_cell == 0xFFFF_FFFF_FFFF_FFFF)
}
