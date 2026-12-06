// Why: Staged Win64 installations need fixed-size 96-byte unwind prefixes and RUNTIME_FUNCTION rows covering primary, cold, and entry stubs.
// What: FirstUnwind, FirstSharedUnwind, and builders for primary, chained, full-entry, GPR-only entry, and shared-adapter unwind records.
// How: Serializes UNWIND_INFO templates and RUNTIME_FUNCTION RVAs into a 96-byte prefix ahead of each code extent, chaining cold paths back to the primary frame.

import oct_platform.vm
import masm

const FirstUnwindPrefixBytes: int = 96
const FirstUnwindColdAt: int = 64
const FirstUnwindRowCount: int = 5
const FirstUnwindRowsBytes: int = FirstUnwindRowCount * UnwRuntimeFunctionBytes

struct FirstUnwind {
    region_bytes: u32
    start: u32
    end: u32
    prefix: [FirstUnwindPrefixBytes]u8
}

struct FirstSharedUnwind {
    prefix_at: u32
    // Two aligned rows with their own templates. There is no row for the enclosing SharedStubs extent.
    prefix: [2][FirstUnwindPrefixBytes]u8
}

// primary_bytes is the finalized offset of LimitSlow from the frame start. LimitSlow and DepthSlow
// change the stack outside the primary prologue. Verify their unwind coverage separately.
FirstUnwindPrimaryFrame(region_bytes: u32, start: u32, primary_bytes: int, ends: masm.FrameUnwind): ?FirstUnwind {
    info := BuildFrameUnwind(ends) else { return none }
    return FirstUnwindPrefix(region_bytes, start, primary_bytes, &info)
}

// The reviewed cold paths retain rbp. A chain preserves the primary frame identity across the backward rejoin.
FirstUnwindChainedFrame(region_bytes: u32, start: u32, native_bytes: int,
    ends: masm.FrameUnwind, cold: masm.FrameColdUnwind): ?(frame: FirstUnwind, row: [12]u8) {
    info := BuildFrameUnwind(ends) else { return none }
    var frame := FirstUnwindPrefix(region_bytes, start, cold.limit_start, &info) else { return none }
    if native_bytes <= cold.limit_start || native_bytes > int(region_bytes - start) ||
        info.Bytes().Len() > FirstUnwindColdAt - UnwRuntimeFunctionBytes {
        return none
    }
    var chain := UnwindInfo.Begin(0, info.bytes[3])
    chain.bytes[0] |= 4 << 3 // UNW_FLAG_CHAININFO
    (mut chain.bytes[UnwHeaderBytes..UnwHeaderBytes + UnwRuntimeFunctionBytes]).CopyFrom(frame.prefix[..UnwRuntimeFunctionBytes])
    chain.used += UnwRuntimeFunctionBytes
    at := start - Trunc[u32](FirstUnwindPrefixBytes - FirstUnwindColdAt)
    row := BuildUnwindFunction(region_bytes, frame.end, start + Trunc[u32](native_bytes), at, &chain) else { return none }
    (mut frame.prefix[FirstUnwindColdAt..FirstUnwindColdAt + chain.used]).CopyFrom(chain.Bytes())
    return some((frame: frame, row: row))
}

// The range must be a separately placed route-3 entry. The enclosing SharedStubs range has other prologues.
FirstUnwindEntry(region_bytes: u32, start: u32, code_bytes: int, ends: masm.EntryUnwind): ?FirstUnwind {
    info := BuildEntryUnwind(ends) else { return none }
    return FirstUnwindPrefix(region_bytes, start, code_bytes, &info)
}

// Lightweight GPR-only route-3 entry unwind record (omits Win64 xmm6..xmm15 saves for GPR-clean Glint).
FirstUnwindEntryGprOnly(region_bytes: u32, start: u32, code_bytes: int, ends: masm.EntryUnwind): ?FirstUnwind {
    info := BuildEntryGprOnlyUnwind(ends) else { return none }
    return FirstUnwindPrefix(region_bytes, start, code_bytes, &info)
}

// Reserve the two records together before the staged SharedStubs copy. EnterRay's cold paths are
// contiguous code after its primary, and EnterNative remains outside this one-shot's reach.
// The rows use the same region base; they do not confer CodeMap lookup or registration authority.
FirstUnwindAdapterRows(region_bytes: u32, start: u32, staged: &FirstAdapterStubs): ?FirstSharedUnwind {
    prefix_bytes := Trunc[u32](2 * FirstUnwindPrefixBytes)
    ray_end := staged.ray.cold.limit_start
    stubs := staged.image.stubs
    if start < prefix_bytes || start > region_bytes || start % 4 != 0 ||
        stubs.Len() != 3 || stubs[masm.SharedStubId.EnterRay.Id()] != 0 ||
        staged.ray.end != int(stubs[masm.SharedStubId.EnterNative.Id()]) ||
        staged.entry_start != int(stubs[SharedEntryStubId]) || staged.entry_end != staged.image.code.Len() ||
        ray_end <= 0 || ray_end >= staged.ray.end || staged.ray.end >= staged.entry_start ||
        staged.entry_start >= staged.entry_end || staged.entry_end > int(region_bytes - start) ||
        !AdpVerifyRay(staged.image.code, staged.image.relocs, &staged.ray) {
        return none
    }
    at := start - prefix_bytes
    ray := BuildFrameUnwind(staged.ray.primary) else { return none }
    entry := BuildEntryUnwind(staged.entry) else { return none }
    ray_row := FirstUnwindRecord(region_bytes, at, start, start + Trunc[u32](ray_end), &ray) else { return none }
    entry_row := FirstUnwindRecord(region_bytes, at + Trunc[u32](FirstUnwindPrefixBytes),
        start + Trunc[u32](staged.entry_start), start + Trunc[u32](staged.entry_end), &entry) else { return none }
    return some(FirstSharedUnwind(prefix_at: at, prefix: [ray_row, entry_row]))
}

FirstUnwindPrefix(region_bytes: u32, start: u32, code_bytes: int, info: &UnwindInfo): ?FirstUnwind {
    prefix_bytes := Trunc[u32](FirstUnwindPrefixBytes)
    if start < prefix_bytes || start > region_bytes || start % 4 != 0 ||
        code_bytes <= 0 || code_bytes > int(region_bytes - start) {
        return none
    }
    end := start + Trunc[u32](code_bytes)
    prefix := FirstUnwindRecord(region_bytes, start - prefix_bytes, start, end, info) else { return none }
    return some(FirstUnwind(region_bytes: region_bytes, start: start, end: end, prefix: prefix))
}

FirstUnwindRecord(region_bytes: u32, at: u32, start: u32, end: u32, info: &UnwindInfo): ?[FirstUnwindPrefixBytes]u8 {
    template := info.Bytes()
    if at > start || start - at < Trunc[u32](FirstUnwindPrefixBytes) ||
        template.Len() > FirstUnwindPrefixBytes - UnwRuntimeFunctionBytes {
        return none
    }
    template_at := at + Trunc[u32](UnwRuntimeFunctionBytes)
    row := BuildUnwindFunction(region_bytes, start, end, template_at, info) else { return none }
    var out: [FirstUnwindPrefixBytes]u8 = [0; FirstUnwindPrefixBytes]
    (mut out[0..UnwRuntimeFunctionBytes]).CopyFrom(row[..])
    (mut out[UnwRuntimeFunctionBytes..UnwRuntimeFunctionBytes + template.Len()]).CopyFrom(template)
    return some(out)
}

// Check the exact extent from one CodeMap snapshot against the prepared extent.
// The returned word is arithmetic only. Installation must prove this range's sealed placement and ownership,
// then keep the region alive for the entire OS use of the row, including after the callback returns.
FirstUnwind.RowAddress(&self, region_base: u64, range: vm.CodeRange, pc: u64): ?u64 {
    if region_base == 0 || region_base % 4 != 0 || region_base > 0xFFFF_FFFF_FFFF_FFFF - u64(self.region_bytes) {
        return none
    }
    if range.start != region_base + u64(self.start) || range.end != region_base + u64(self.end) ||
        pc < range.start || pc >= range.end {
        return none
    }
    return some(range.start - Trunc[u64](FirstUnwindPrefixBytes))
}
