// Why: JIT activations from the first Glint/Ray path need dedicated entry-record bounds checking and native stack-walk validation.
// What: `FirstGlintFrames`, `FirstGlintEntryEnv`, `CheckFirstGlintStack`, and `ReadDirectWin64Exit`.
// How: validates alignment and live-stack containment of the Win64 entry record and walks native frames verifying empty spill maps at exact return PCs.

import cx
import oct_platform.vm
import std.raw
import trusted

/// Borrowed framed extents and their serialized stack-map tables from the
/// published installation owner while its code and maps are live. Route 3 is the entry stop.
export struct FirstGlintFrames {
    export glint: vm.CodeRange
    export ray: vm.CodeRange
    export glint_maps: [10]u32
    export ray_maps: [10]u32
}

// CT1.4 and CT2.5: the Win64 route-3 record (288 bytes), its alignment pad and the Mk return address.
// The entry stub's lower 32 bytes of shadow space are below the entry record address.
const FirstGlintEntrySpan: u64 = 304
// EntryRoute puts the record 32 bytes above the call's rsp. The call and callee's push each add a word.
const FirstGlintEntryRbpGap: u64 = 48
// The SysV EntryRoute puts the record at the call's rsp: only the call's and the callee's words lie between.
const SysVEntryRbpGap: u64 = 16

// The least distance from a route-3 callee's rbp up to its entry record on this host. Win64 keeps the entry stub's
// 32 bytes of shadow space below the record; SysV has none.
NativeEntryRbpGap(): u64 {
    return if Target.os == Os.Windows { FirstGlintEntryRbpGap } else { SysVEntryRbpGap }
}

LiveTaskStack.ReadFirstGlintEntry(&self, entry: u64): ?EntryRecord {
    if (entry & 15) != 0 || !self.Contains(entry, FirstGlintEntrySpan) {
        return none
    }
    record := self.ReadEntryRecord(entry) else { return none }
    return if record.start_rbp == entry { some(record) } else { none }
}

/// Recovers the `Env` address lent to the route-3 activation. The caller still owns the
/// type and lifetime proof for the Env loan and checks its Cx and agent association before any shim effects.
export FirstGlintEntryEnv(entry: u64, env_len: u64): uint {
    live := RunningStack() else { return 0 }
    record := live.ReadFirstGlintEntry(entry) else { return 0 }
    if env_len == 0 || record.env < entry + FirstGlintEntrySpan || !live.Contains(record.env, env_len) {
        return 0
    }
    return Trunc[uint](record.env)
}

struct FirstGlintVisitor {}

impl RootVisitor for FirstGlintVisitor {
    VmCells(mut self, vs: mut VmStack, lo: u64, hi: u64) {
        _ = self
        _ = vs
        _ = lo
        _ = hi
    }
}

/// Checks a running first-Glint safepoint with the ordinary native root walk. Requires the live task's activation and
/// the published installation owner's metadata. Native spill lists must be empty at every exact return PC.
export CheckFirstGlintStack(c: &cx.Cx, vs: mut VmStack, code_table: &trusted.CodeTable, native: &FirstGlintFrames): WalkError!WalkCounts {
    if c.entry_top == 0 {
        fail BrokenEntryChain(entry_record: 0)
    }
    var visitor := FirstGlintVisitor()
    return try WalkRootsMode(c, vs, code_table, mut visitor, some(native), none, WalkFirstGlint)
}

// CT1 and CT1.4: the three consecutive words at rbp-8, rbp and rbp+8. J16's descriptor push zero-extends.
struct NativeFrameHeader {
    descriptor: u64
    caller_rbp: u64
    return_pc: u64
}

LiveTaskStack.ReadNativeFrame(&self, rbp: u64, floor: u64, stop: u64): ?NativeFrameHeader {
    if (rbp & 15) != 0 || rbp < 8 || rbp >= stop || stop - rbp < NativeEntryRbpGap() {
        return none
    }
    addr := rbp - 8
    if addr < floor || !self.Contains(addr, 24) {
        return none
    }
    unsafe "invariant: the three frame words are aligned and lie inside the running task's committed live stack, and every bit pattern is a valid NativeFrameHeader; established by: RunningStack and Contains" {
        return some(raw.Read[NativeFrameHeader](raw.FromAddr[NativeFrameHeader](Trunc[uint](addr))))
    }
}

/// CT1.2 and CT1.4. Reads the exit descriptor and route-3 return PC for a single direct Win64 activation
/// on this running task. The issuer still has to establish each PC's retained code object.
export ReadDirectWin64Exit(c: &cx.Cx, vs: &VmStack, env_addr: u64, env_size: u64,
    function: u32, arity: u16, regs: u16, args_only: bool): ?(descriptor: u64, route_pc: u64, bytes_below_rbp: u64) {
    return ReadDirectWin64ExitMode(c, vs, env_addr, env_size, function, arity, regs, args_only, false)
}

ReadDirectWin64ExitMode(c: &cx.Cx, vs: &VmStack, env_addr: u64, env_size: u64,
    function: u32, arity: u16, regs: u16, args_only: bool, allow_zero_depth: bool): ?(descriptor: u64, route_pc: u64, bytes_below_rbp: u64) {
    if Target.os != Os.Windows || Target.arch != Arch.X64 || u64(c.vm_base) != vs.Base() ||
        c.vm_sp > c.vm_limit || c.vm_sp > vs.CommittedBytes() || c.js_depth > c.js_depth_limit ||
        (!allow_zero_depth && c.js_depth == 0) {
        return none
    }
    fp := c.lumen_fp
    marker_bytes := NativeMarkerCells * VmStackCellBytes
    if ((fp | c.vm_sp) & 7) != 0 || fp < marker_bytes || fp > c.vm_sp ||
        c.vm_sp - fp < LumenHeaderFixedCells * VmStackCellBytes {
        return none
    }
    h := vs.ReadFrameHeader(fp)
    marker := fp - marker_bytes
    if h.caller_vm_sp != marker || h.code_cell != EncodeLumenCodeCell(function, args_only) || h.caller_realm != u64(c.realm) ||
        h.argc > 0x0FFF_FFFF || LumenFrameBytes(arity, regs, h.argc) != c.vm_sp - fp ||
        vs.ReadFrameCell(marker, CellCodeRecord) != EncodeNativeMarkerCell() {
        return none
    }
    entry := u64(c.entry_top)
    m := vs.ReadNativeMarker(marker)
    if entry == 0 || m.entry_record != entry || (m.caller_vm_sp & 7) != 0 ||
        (marker == 0 && m.caller_vm_sp != 0) || (marker != 0 && m.caller_vm_sp >= marker) {
        return none
    }
    live := RunningStack() else { return none }
    record := live.ReadFirstGlintEntry(entry) else { return none }
    if record.caller_vm_sp != c.vm_sp || record.caller_realm != u64(c.realm) || record.env != env_addr ||
        (record.prev_entry_top | record.prev_exit_fp | record.prev_exit_pc) != 0 ||
        env_size == 0 || env_addr < entry + FirstGlintEntrySpan || !live.Contains(env_addr, env_size) {
        return none
    }
    exit := ExitOf(c)
    frame := live.ReadNativeFrame(exit.fp, live.sp, entry) else { return none }
    if frame.caller_rbp != entry || entry - exit.fp != FirstGlintEntryRbpGap || exit.pc == 0 || frame.return_pc == 0 {
        return none
    }
    return some((descriptor: frame.descriptor, route_pc: frame.return_pc, bytes_below_rbp: exit.fp - live.sp))
}

FirstGlintFrames.ValidFrame(&self, code_table: &trusted.CodeTable, pc: u64, descriptor: u64): bool {
    // CT8.7: validate the live lookup against the retained exact installation extent before using its index.
    // The dedicated owner retains the ranges and objects across the activation, including this lock-free walk.
    got := vm.CodeMapLookup(pc) else { return false }
    if got.start == self.glint.start {
        return FirstGlintFrameMatches(code_table, &got, &self.glint, trusted.CodeKindGlintFn, 1, &self.glint_maps, pc, descriptor)
    }
    return FirstGlintFrameMatches(code_table, &got, &self.ray, trusted.CodeKindSharedStubs, 4, &self.ray_maps, pc, descriptor)
}

FirstGlintFrameMatches(code_table: &trusted.CodeTable, got: &vm.CodeRange, owned: &vm.CodeRange, code_kind: u8,
    frame_kind: u64, words: &[10]u32, pc: u64, descriptor: u64): bool {
    if got.start != owned.start || got.end != owned.end || got.cluster_id != owned.cluster_id ||
        got.code_index != owned.code_index || got.code_index > trusted.CodeIndexMask ||
        got.code_index >= code_table.CommittedLen() || pc < got.start || pc >= got.end {
        return false
    }
    obj := code_table.GetCodeObject(got.code_index) else { return false }
    // CT1's frame kinds are Glint (1) and stub (4). Compare all 64 bits of the pushed word.
    if obj.Kind() != code_kind || obj.CodeIndex() != got.code_index || obj.EntryAddr() != got.start ||
        descriptor != ((frame_kind << 28) | u64(got.code_index)) {
        return false
    }
    return FirstGlintMap(words, got.end - got.start, pc - got.start)
}

FirstGlintMap(words: &[10]u32, size: u64, pc_offset: u64): bool {
    // The installed tables have four return PCs sharing a single zero-slot map at word 9 (CT1.5).
    if words[0] != 4 || words[9] != 0 || pc_offset > 0xFFFF_FFFF {
        return false
    }
    var prev: u32 = 0
    for i in 1..5 {
        at := words[i]
        if at <= prev || u64(at) >= size || words[i + 4] != 9 {
            return false
        }
        prev = at
    }
    maps := StackMaps.Of(words)
    m := maps.Lookup(Trunc[u32](pc_offset)) else { return false }
    return m.Len() == 0
}

FirstGlintFrames.WalkActivation(&self, live: &LiveTaskStack, code_table: &trusted.CodeTable, entry: u64, record: &EntryRecord,
    exit: ExitRecord, floor: u64): bool {
    if record.prev_entry_top != 0 && record.prev_entry_top < entry + FirstGlintEntrySpan {
        return false
    }
    var cur := exit
    for {
        header := live.ReadNativeFrame(cur.fp, floor, entry) else { return false }
        if !self.ValidFrame(code_table, cur.pc, header.descriptor) {
            return false
        }
        // The saved caller's frame cannot overlap the current header. At the exact stop there is no descriptor.
        next := header.caller_rbp
        if next == entry {
            return entry - cur.fp == FirstGlintEntryRbpGap
        }
        if next <= cur.fp || next - cur.fp < 24 || next > entry {
            return false
        }
        cur = ExitRecord(fp: next, pc: header.return_pc)
    }
}
