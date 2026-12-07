import cx
import oct_platform.vm
import std.raw
import trusted
import word

// CT1's frame layout, as in oct_jit.layout. The heap cannot import the emitter.
const HeliosDefaultClosureBelow: u64 = 24
const HeliosDefaultHeaderAbove: u64 = 16
const HeliosDefaultFrameKind: u64 = 2
const HeliosDefaultKindShift: int = 28
const HeliosNativeWordBytes: u64 = 8
const HeliosLimitReserveBytes: u64 = 56

/// CT1.4 native frame descriptor kind for compiled WebAssembly functions (`plan/W1.md`, `L-677`).
export const FrameKindWasm: u32 = 6

// L-484 and L-490: Validate and the three cold return PCs share the sole CT1.5 closure map.
const HeliosDefaultSites: int = 4
const HeliosDefaultMapAt: int = 1 + 2 * HeliosDefaultSites
const HeliosDefaultMapWords: int = HeliosDefaultMapAt + 2

/// Immutable Win64 default-entry root metadata for one bounded code extent and its issuing table.
/// It is not evidence that the code was installed or that any frame or map lookup is live.
export view struct HeliosDefaultRoots {
    table: &trusted.CodeTable
    owned: vm.CodeRange
    words: [HeliosDefaultMapWords]u32
}

/// Live Win64 default-entry Helios metadata borrowed from the published installation owner for one activation.
export view struct LiveHeliosFrames {
    export roots: HeliosDefaultRoots
    export ray: vm.CodeRange
    export ray_maps: [10]u32
    export entry_return: u64
    export stack_bytes: u64
    export function: u32
}

// A direct Win64 route-3 activation over an exclusive backing slice. Only WalkOwnedHeliosRoots constructs it.
struct OwnedHeliosFrame {
    entry: u64
    record: EntryRecord
    lumen_fp: u64
    closure: int
    closure_word: word.Value
}

/// The visitor for a tagged Helios closure slot. A moving visitor replaces its cage index in place (CT3.5).
export interface HeliosRootVisitor {
    TaggedRoot(mut self, slot: mut word.Value)
}

/// Checks the whole consolidated CT1.5 table and retains its words by value. The staged range can name an
/// unpublished slot. The installer must prove the range and return offsets came from the same finalized object.
export StageHeliosDefaultRoots(table: &trusted.CodeTable, owned: vm.CodeRange, words: []u32): ?HeliosDefaultRoots from table {
    if owned.start == 0 || owned.start >= owned.end || owned.end - owned.start > 0xFFFF_FFFF ||
        owned.code_index > trusted.CodeIndexMask || owned.code_index >= table.CommittedLen() ||
        words.Len() != HeliosDefaultMapWords || words[0] != u32(HeliosDefaultSites) ||
        words[HeliosDefaultMapAt] != 1 {
        return none
    }
    var prev: u32 = 0
    for i in 1..(HeliosDefaultSites + 1) {
        pc := words[i]
        if pc <= prev || u64(pc) >= owned.end - owned.start || words[HeliosDefaultSites + i] != u32(HeliosDefaultMapAt) {
            return none
        }
        prev = pc
    }
    slot := DecodeMapSlot(words[HeliosDefaultMapAt + 1])
    if !slot.tagged || slot.rbp_offset != -i64(HeliosDefaultClosureBelow) {
        return none
    }
    var copy: [HeliosDefaultMapWords]u32 = [0; HeliosDefaultMapWords]
    (mut copy[..]).CopyFrom(words)
    return some(HeliosDefaultRoots(table: table, owned: owned, words: copy))
}

/// Locates the single tagged closure slot for an exact return PC without reading memory there (CT1.4, CT1.5,
/// CT3.2, CT8.7). The trusted caller supplies the authoritative lookup and descriptor, and a single frame's
/// owned half-open stack extent [floor, stop). This cannot prove their origin or grant a read/write loan.
/// The caller must also retain the same code object across this query, not just its table and index (CT8.5).
export HeliosDefaultRoots.Locate(&self, got: &vm.CodeRange, pc: u64, descriptor: u64, rbp: u64,
    floor: u64, stop: u64): ?u64 {
    owned := self.owned
    if got.start != owned.start || got.end != owned.end || got.cluster_id != owned.cluster_id ||
        got.code_index != owned.code_index || pc < owned.start || pc >= owned.end ||
        descriptor != ((HeliosDefaultFrameKind << HeliosDefaultKindShift) | u64(owned.code_index)) {
        return none
    }
    // Bound the full closure word and descriptor below rbp and the caller RBP/PC above it.
    if (rbp & 15) != 0 || rbp < floor || rbp - floor < HeliosDefaultClosureBelow ||
        rbp > stop || stop - rbp < HeliosDefaultHeaderAbove {
        return none
    }
    maps := StackMaps.Of(self.words[..])
    if maps.Lookup(Trunc[u32](pc - owned.start)).IsNone() {
        return none
    }
    // Only exact candidates load the table. Staging proved the index is in its growing committed prefix.
    obj := self.table.GetCodeObject(owned.code_index) else { return none }
    if obj.Kind() != trusted.CodeKindHeliosFn || obj.CodeIndex() != owned.code_index || obj.EntryAddr() != owned.start {
        return none
    }
    return some(rbp - HeliosDefaultClosureBelow)
}

/// Visits the Lumen and native roots of one staged Win64 default Helios activation, with a direct route-3 caller.
/// The caller supplies the exact CT8.7 snapshot and maps for the same retained code object and an exclusive
/// slice of the frame and entry record storage. No address from the stack records grants access to memory.
/// The shared CT1 walk validates the chain before lending either stack's roots. The visitor rewrites only the
/// supplied value cells, preserving their frame headers. The live owner must establish custody and object lifetime.
export WalkOwnedHeliosRoots[V: RootVisitor + HeliosRootVisitor](c: &cx.Cx, vs: mut VmStack,
    code_table: &trusted.CodeTable, roots: &HeliosDefaultRoots, snapshot: &vm.CodeMapSnapshot,
    slots: mut []word.Value, v: mut V): WalkError!WalkCounts {
    if raw.Addr(raw.Of(code_table)) != raw.Addr(raw.Of(roots.table)) {
        fail BrokenEntryChain(entry_record: u64(c.entry_top))
    }
    frame := roots.OwnedFrame(c, snapshot, slots[..]) else { fail BrokenEntryChain(entry_record: u64(c.entry_top)) }
    _ = try WalkRootsMode(c, vs, code_table, v, none, some(&frame), WalkHeliosPreflight)
    var counts := try WalkRootsMode(c, vs, code_table, v, none, some(&frame), WalkHeliosVisit)
    v.TaggedRoot(mut slots[frame.closure])
    counts.cells += 1
    return counts
}

struct HeliosPreflightVisitor {}

impl RootVisitor for HeliosPreflightVisitor {
    VmCells(mut self, vs: mut VmStack, lo: u64, hi: u64) {
        _ = self
        _ = vs
        _ = lo
        _ = hi
    }
}

impl HeliosRootVisitor for HeliosPreflightVisitor {
    TaggedRoot(mut self, slot: mut word.Value) {
        _ = self
        _ = slot
    }
}

/// Variable-length CT1.5 stack-map entry for one compiled Glint, Helios, SharedStubs, or Wasm code extent (`O11`, `L-677`).
export view struct LiveNativeFrameMap {
    export table: &trusted.CodeTable
    export range: vm.CodeRange
    export frame_kind: u32
    export smap_words: []u32
}

/// Validates a variable-length CT1.5 `StackMaps` table for one compiled code extent (`O11`, `L-677`).
/// Checks ascending safepoint PCs within `[0, range.end - range.start)`, valid map bounds, and 8-byte aligned
/// negative `rbp` spill/closure offsets (`<= -16` for Wasm frames below `[rbp - 8]` descriptor, `<= -24` for
/// JS frames), without panicking on malformed input (G1).
export StageVariableStackMap(
    table: &trusted.CodeTable,
    owned: vm.CodeRange,
    frame_kind: u32,
    words: []u32,
): ?LiveNativeFrameMap from table, words {
    if owned.start == 0 || owned.start >= owned.end || owned.end - owned.start > 0xFFFF_FFFF ||
        owned.code_index > trusted.CodeIndexMask || owned.code_index >= table.CommittedLen() ||
        (frame_kind != 1 && frame_kind != 2 && frame_kind != 4 && frame_kind != FrameKindWasm) || words.Len() == 0 {
        return none
    }
    n := Cast[int](words[0])
    if n < 0 || 1 + 2 * n > words.Len() {
        return none
    }
    span := owned.end - owned.start
    max_slot_offset := if frame_kind == FrameKindWasm { -i64(HeliosDefaultHeaderAbove) } else { -i64(HeliosDefaultClosureBelow) }
    var prev: u32 = 0
    for i in 0..n {
        pc := words[1 + i]
        if (i > 0 && pc <= prev) || u64(pc) >= span {
            return none
        }
        prev = pc
        m := Cast[int](words[1 + n + i])
        if m >= words.Len() {
            return none
        }
        count := Cast[int](words[m])
        if count > words.Len() - (m + 1) {
            return none
        }
        for k in 0..count {
            slot := DecodeMapSlot(words[m + 1 + k])
            if (slot.rbp_offset & 7) != 0 || slot.rbp_offset > max_slot_offset {
                return none
            }
        }
    }
    return some(LiveNativeFrameMap(table: table, range: owned, frame_kind: frame_kind, smap_words: words))
}

ReadLiveStackWord(live: &LiveTaskStack, addr: u64): ?u64 {
    if !live.Contains(addr, HeliosNativeWordBytes) {
        return none
    }
    unsafe "invariant: addr is 8-byte aligned inside the running task's committed live stack and holds a validated CT1.5 frame or GC root word; established by: RunningStack, Contains, and StackMaps verification" {
        return some(raw.Read[u64](raw.FromAddr[u64](Trunc[uint](addr))))
    }
}

WriteLiveStackWord(live: &LiveTaskStack, addr: u64, value: u64): bool {
    if !live.Contains(addr, HeliosNativeWordBytes) {
        return false
    }
    unsafe "invariant: addr is 8-byte aligned inside the running task's committed live stack and holds a validated CT1.5 GC root slot; established by: RunningStack, Contains, and StackMaps verification" {
        raw.Write(raw.FromAddr[u64](Trunc[uint](addr)), value)
    }
    return true
}

FindLiveFrameMap(maps: []LiveNativeFrameMap, got: &vm.CodeRange, descriptor: u64, code_table: &trusted.CodeTable): ?int {
    table_addr := raw.Addr(raw.Of(code_table))
    for i in 0..maps.Len() {
        m := &maps[i]
        if raw.Addr(raw.Of(m.table)) != table_addr {
            continue
        }
        if m.range.start == got.start && m.range.end == got.end &&
            m.range.cluster_id == got.cluster_id && m.range.code_index == got.code_index &&
            descriptor == ((u64(m.frame_kind) << HeliosDefaultKindShift) | u64(got.code_index)) {
            return some(i)
        }
    }
    return none
}

ExpectedCodeKindForFrame(frame_kind: u32): u8 {
    return match frame_kind {
        1 { trusted.CodeKindGlintFn }
        2 { trusted.CodeKindHeliosFn }
        4 { trusted.CodeKindSharedStubs }
        6 { trusted.CodeKindWasmFn }
        _ { trusted.CodeKindFree }
    }
}

NativeSlotAddr(rbp: u64, rbp_offset: i64, floor: u64): ?u64 {
    if rbp_offset >= 0 || (rbp_offset & 7) != 0 {
        return none
    }
    below := Cast[u64](-rbp_offset)
    if below > rbp || rbp - below < floor {
        return none
    }
    return some(rbp - below)
}

/// Static lookup provider for variable-length CT1.5 `StackMaps` during native stack walking (zero allocation; `[B-7]`).
export interface LiveNativeMapProvider {
    LookupFrameMap(&self, got: &vm.CodeRange, descriptor: u64, code_table: &trusted.CodeTable): ?LiveNativeFrameMap from self, code_table
}

view struct SliceNativeMapProvider {
    maps: []LiveNativeFrameMap
}

impl LiveNativeMapProvider for SliceNativeMapProvider {
    LookupFrameMap(&self, got: &vm.CodeRange, descriptor: u64, code_table: &trusted.CodeTable): ?LiveNativeFrameMap from self, code_table {
        mi := FindLiveFrameMap(self.maps, got, descriptor, code_table) else { return none }
        m := &self.maps[mi]
        return some(LiveNativeFrameMap(table: m.table, range: m.range, frame_kind: m.frame_kind, smap_words: m.smap_words))
    }
}

/// Walks the full `cx.entry_top` -> `prev_entry_top` nested activation chain and every native `rbp` -> `[rbp+0]`
/// frame chain using variable-length `StackMaps` (`O11`, CT1.4, CT1.5, CT3.2, CT3.3, CT3.5).
/// Performs a read-only preflight over the entire VM and native stacks before visiting or rewriting any root.
export WalkLiveNativeChain[V: RootVisitor + HeliosRootVisitor](
    c: &cx.Cx,
    vs: mut VmStack,
    code_table: &trusted.CodeTable,
    maps: []LiveNativeFrameMap,
    v: mut V,
): WalkError!WalkCounts {
    entry0 := u64(c.entry_top)
    if entry0 == 0 {
        return try WalkRoots(c, vs, code_table, v)
    }
    live := RunningStack() else { fail BrokenEntryChain(entry_record: entry0) }
    prov := SliceNativeMapProvider(maps: maps)
    var pre := HeliosPreflightVisitor()
    _ = try WalkRoots(c, vs, code_table, mut pre)
    _ = try WalkNativeChainPass(&live, c, code_table, &prov, mut pre, false)
    var counts := try WalkRoots(c, vs, code_table, v)
    native_cells := try WalkNativeChainPass(&live, c, code_table, &prov, v, true)
    counts.cells += native_cells
    return counts
}

struct NativeSnapshotVisitor {
    out: mut List[u64]
    oom: bool
}

impl HeliosRootVisitor for NativeSnapshotVisitor {
    TaggedRoot(mut self, slot: mut word.Value) {
        if self.oom {
            return
        }
        self.out.Push(u64(*slot)) else {
            self.oom = true
        }
    }
}

struct NativeWriteBackVisitor {
    words: []u64
    at: int
}

impl HeliosRootVisitor for NativeWriteBackVisitor {
    TaggedRoot(mut self, slot: mut word.Value) {
        if self.at < self.words.Len() {
            *slot = word.Value(self.words[self.at])
            self.at += 1
        }
    }
}

/// Validates and snapshots all live native Helios stack-map roots across the full `cx.entry_top` chain into `out` (`[B-7]`).
/// Zero heap allocation for map lookup via `P: LiveNativeMapProvider`. Returns `Ok(true)` on success, `Ok(false)` on OOM,
/// or `WalkError` if the native entry/frame chain is corrupt.
export SnapshotLiveNativeRoots[P: LiveNativeMapProvider](
    c: &cx.Cx,
    code_table: &trusted.CodeTable,
    provider: &P,
    out: mut List[u64],
): WalkError!bool {
    out.Clear()
    entry0 := u64(c.entry_top)
    if entry0 == 0 {
        return true
    }
    live := RunningStack() else { fail BrokenEntryChain(entry_record: entry0) }
    var pre := HeliosPreflightVisitor()
    _ = try WalkNativeChainPass(&live, c, code_table, provider, mut pre, false)
    var snap := NativeSnapshotVisitor(out: out, oom: false)
    _ = try WalkNativeChainPass(&live, c, code_table, provider, mut snap, true)
    return !snap.oom
}

/// Writes relocated GC root words from `words` back into the live native Helios stack slots in place (`[B-7]`).
export WriteBackLiveNativeRoots[P: LiveNativeMapProvider](
    c: &cx.Cx,
    code_table: &trusted.CodeTable,
    provider: &P,
    words: []u64,
): WalkError!void {
    entry0 := u64(c.entry_top)
    if entry0 == 0 || words.Len() == 0 {
        return
    }
    live := RunningStack() else { fail BrokenEntryChain(entry_record: entry0) }
    var wb := NativeWriteBackVisitor(words: words, at: 0)
    _ = try WalkNativeChainPass(&live, c, code_table, provider, mut wb, true)
}

WalkNativeChainPass[P: LiveNativeMapProvider, V: HeliosRootVisitor](
    live: &LiveTaskStack,
    c: &cx.Cx,
    code_table: &trusted.CodeTable,
    provider: &P,
    v: mut V,
    visit: bool,
): WalkError!u64 {
    var visited_slots: u64 = 0
    var entry := u64(c.entry_top)
    var exit := ExitOf(c)
    var floor := live.sp
    for entry != 0 {
        if (entry & 15) != 0 || entry < floor {
            fail BrokenEntryChain(entry_record: entry)
        }
        record := live.ReadEntryRecord(entry) else { fail BrokenEntryChain(entry_record: entry) }
        if record.start_rbp != entry {
            fail BrokenEntryChain(entry_record: entry)
        }
        var cur_rbp := exit.fp
        var cur_pc := exit.pc
        var min_rbp := floor
        if cur_rbp == 0 || cur_pc == 0 {
            fail BrokenEntryChain(entry_record: entry)
        }
        for cur_rbp != entry {
            if (cur_rbp & 15) != 0 || cur_rbp < min_rbp || cur_rbp >= entry {
                fail BrokenEntryChain(entry_record: entry)
            }
            hdr := live.ReadNativeFrame(cur_rbp, min_rbp, entry) else { fail BrokenEntryChain(entry_record: entry) }
            if hdr.caller_rbp <= cur_rbp || hdr.caller_rbp > entry || hdr.return_pc == 0 {
                fail BrokenEntryChain(entry_record: entry)
            }
            got := vm.CodeMapLookup(cur_pc) else { fail BrokenEntryChain(entry_record: entry) }
            if got.code_index > trusted.CodeIndexMask || got.code_index >= code_table.CommittedLen() {
                fail BrokenEntryChain(entry_record: entry)
            }
            obj := code_table.GetCodeObject(got.code_index) else { fail BrokenEntryChain(entry_record: entry) }
            // `[B-7]`: verified Glint native frames (`frame_kind == 1`) hold all JS roots in VmStack Lumen cells
            // (zero native spill roots); validate CodeTable object + descriptor and step past cleanly.
            frame_kind := Trunc[u32](hdr.descriptor >> HeliosDefaultKindShift)
            if frame_kind == 1 {
                if hdr.descriptor != ((u64(1) << HeliosDefaultKindShift) | u64(got.code_index)) ||
                    obj.Kind() != trusted.CodeKindGlintFn || obj.CodeIndex() != got.code_index ||
                    obj.EntryAddr() != got.start {
                    fail BrokenEntryChain(entry_record: entry)
                }
                min_rbp = cur_rbp + HeliosDefaultHeaderAbove
                cur_rbp = hdr.caller_rbp
                cur_pc = hdr.return_pc
                continue
            }
            m := provider.LookupFrameMap(&got, hdr.descriptor, code_table) else {
                // Wasm frames (`FrameKindWasm == 6`) with zero spilled GC roots (e.g., pure numeric Wasm calling
                // a JS import) register no `StackMaps` entry; validate CodeTable object + descriptor and step cleanly.
                if frame_kind == FrameKindWasm {
                    if hdr.descriptor != ((u64(FrameKindWasm) << HeliosDefaultKindShift) | u64(got.code_index)) ||
                        obj.Kind() != trusted.CodeKindWasmFn || obj.CodeIndex() != got.code_index ||
                        obj.EntryAddr() != got.start {
                        fail BrokenEntryChain(entry_record: entry)
                    }
                    min_rbp = cur_rbp + HeliosDefaultHeaderAbove
                    cur_rbp = hdr.caller_rbp
                    cur_pc = hdr.return_pc
                    continue
                }
                fail BrokenEntryChain(entry_record: entry)
            }
            if raw.Addr(raw.Of(m.table)) != raw.Addr(raw.Of(code_table)) ||
                m.range.start != got.start || m.range.end != got.end ||
                m.range.cluster_id != got.cluster_id || m.range.code_index != got.code_index ||
                hdr.descriptor != ((u64(m.frame_kind) << HeliosDefaultKindShift) | u64(got.code_index)) ||
                obj.Kind() != ExpectedCodeKindForFrame(m.frame_kind) ||
                obj.CodeIndex() != got.code_index || obj.EntryAddr() != got.start {
                fail BrokenEntryChain(entry_record: entry)
            }
            sm := StackMaps.Of(m.smap_words)
            smap := sm.Lookup(Trunc[u32](cur_pc - got.start)) else {
                fail BrokenEntryChain(entry_record: entry)
            }
            for si in 0..smap.Len() {
                slot := smap.Slot(si)
                slot_addr := NativeSlotAddr(cur_rbp, slot.rbp_offset, live.sp) else {
                    fail BrokenEntryChain(entry_record: entry)
                }
                orig := ReadLiveStackWord(live, slot_addr) else {
                    fail BrokenEntryChain(entry_record: entry)
                }
                if visit {
                    if slot.tagged {
                        var w := orig
                        v.TaggedRoot(mut w)
                        if w != orig {
                            if !WriteLiveStackWord(live, slot_addr, w) {
                                fail BrokenEntryChain(entry_record: entry)
                            }
                        }
                    } else {
                        // CT3.3: bare u32 cage index in the low 32 bits of the 64-bit native spill slot.
                        idx := Trunc[u32](orig)
                        if idx != 0 {
                            var boxed: word.Value = (u64(word.HiObject) << 32) | u64(idx)
                            v.TaggedRoot(mut boxed)
                            new_idx := word.RefIndex(boxed)
                            if new_idx != idx {
                                updated := (orig & 0xFFFF_FFFF_0000_0000) | u64(new_idx)
                                if !WriteLiveStackWord(live, slot_addr, updated) {
                                    fail BrokenEntryChain(entry_record: entry)
                                }
                            }
                        }
                    }
                    visited_slots += 1
                }
            }
            min_rbp = cur_rbp + HeliosDefaultHeaderAbove
            cur_rbp = hdr.caller_rbp
            cur_pc = hdr.return_pc
        }
        floor = entry + EntryRecordPrefixBytes
        exit = record.SavedExit()
        entry = record.prev_entry_top
    }
    return visited_slots
}

/// Validates a live Win64 cold Helios activation (`words[2..4]`, allowing zero `js_depth`) and the caller-owned
/// `env` loan before running a cold shim. Walks both stacks read-only without moving or rewriting roots.
export CheckLiveHeliosColdExit(c: &cx.Cx, vs: mut VmStack, code_table: &trusted.CodeTable,
    frame: &LiveHeliosFrames, env_addr: u64, env_size: u64): WalkError!WalkCounts {
    if env_addr == 0 || env_size == 0 {
        fail BrokenEntryChain(entry_record: u64(c.entry_top))
    }
    var visitor := HeliosPreflightVisitor()
    return try ValidateAndWalkLiveHelios(c, vs, code_table, frame, mut visitor, env_addr, env_size, true, false)
}

/// Visits the Lumen and live Win64 `[rbp - 24]` closure roots of an active default-entry Helios activation.
/// Validates the direct Win64 exit, entry-record chain, CodeMap extents, and CT1.5 closure slot before lending
/// any VM-stack or native root, and writes back a moved object word to `[rbp - 24]` in place.
export WalkLiveHeliosRoots[V: RootVisitor + HeliosRootVisitor](c: &cx.Cx, vs: mut VmStack,
    code_table: &trusted.CodeTable, frame: &LiveHeliosFrames, v: mut V): WalkError!WalkCounts {
    return try ValidateAndWalkLiveHelios(c, vs, code_table, frame, v, 0, HeliosNativeWordBytes, false, true)
}

ValidateAndWalkLiveHelios[V: RootVisitor + HeliosRootVisitor](c: &cx.Cx, vs: mut VmStack,
    code_table: &trusted.CodeTable, frame: &LiveHeliosFrames, v: mut V,
    expected_env: u64, expected_env_size: u64, allow_zero_depth: bool, visit: bool): WalkError!WalkCounts {
    entry := u64(c.entry_top)
    if entry == 0 || raw.Addr(raw.Of(code_table)) != raw.Addr(raw.Of(frame.roots.table)) {
        fail BrokenEntryChain(entry_record: entry)
    }
    live := RunningStack() else { fail BrokenEntryChain(entry_record: entry) }
    record := live.ReadFirstGlintEntry(entry) else { fail BrokenEntryChain(entry_record: entry) }
    env_addr := if expected_env != 0 { expected_env } else { record.env }
    env_size := if expected_env != 0 { expected_env_size } else { HeliosNativeWordBytes }
    if record.env != env_addr || frame.function >= code_table.CommittedLen() {
        fail BrokenEntryChain(entry_record: entry)
    }
    // Nested activations or multi-frame rbp chains delegate to the full variable-depth native chain walker (`O11`).
    if visit && (record.prev_entry_top != 0 || (c.exit_fp != 0 && u64(c.exit_fp) < entry && entry - u64(c.exit_fp) != FirstGlintEntryRbpGap)) {
        m0 := LiveNativeFrameMap(table: code_table, range: frame.roots.owned, frame_kind: Trunc[u32](HeliosDefaultFrameKind), smap_words: frame.roots.words[..])
        m1 := LiveNativeFrameMap(table: code_table, range: frame.ray, frame_kind: 4, smap_words: frame.ray_maps[..])
        chain_maps := [m0, m1]
        return try WalkLiveNativeChain(c, vs, code_table, chain_maps[..], v)
    }
    fn_entry := code_table.GetFunction(frame.function) else { fail BrokenEntryChain(entry_record: entry) }
    if fn_entry.Kind() == trusted.CodeKindNative || fn_entry.Kind() == trusted.CodeKindFnWasm {
        fail BrokenEntryChain(entry_record: entry)
    }
    direct := ReadDirectWin64ExitMode(c, &*vs, env_addr, env_size, frame.function,
        fn_entry.Arity(), fn_entry.Regs(), true, allow_zero_depth) else { fail BrokenEntryChain(entry_record: entry) }
    exit := ExitOf(c)
    got := vm.CodeMapLookup(exit.pc) else { fail BrokenEntryChain(entry_record: entry) }
    slot_addr := frame.roots.Locate(&got, exit.pc, direct.descriptor, exit.fp, live.sp, entry) else {
        fail BrokenEntryChain(entry_record: entry)
    }
    if frame.stack_bytes < HeliosDefaultClosureBelow ||
        (frame.stack_bytes & 15) != HeliosNativeWordBytes ||
        frame.stack_bytes > 0xFFFF_FFFF_FFFF_FFFF - HeliosNativeWordBytes ||
        direct.route_pc != frame.entry_return {
        fail BrokenEntryChain(entry_record: entry)
    }
    pc_off := Trunc[u32](exit.pc - frame.roots.owned.start)
    limit_site := pc_off == frame.roots.words[2] || pc_off == frame.roots.words[3]
    if !visit && !limit_site && pc_off != frame.roots.words[4] {
        fail BrokenEntryChain(entry_record: entry)
    }
    min_below := if limit_site {
        HeliosLimitReserveBytes + HeliosNativeWordBytes
    } else {
        frame.stack_bytes + HeliosNativeWordBytes
    }
    if direct.bytes_below_rbp < min_below {
        fail BrokenEntryChain(entry_record: entry)
    }
    route_got := vm.CodeMapLookup(direct.route_pc) else { fail BrokenEntryChain(entry_record: entry) }
    if route_got.cluster_id != frame.roots.owned.cluster_id || route_got.code_index > trusted.CodeIndexMask ||
        route_got.code_index >= code_table.CommittedLen() {
        fail BrokenEntryChain(entry_record: entry)
    }
    route_obj := code_table.GetCodeObject(route_got.code_index) else { fail BrokenEntryChain(entry_record: entry) }
    if route_obj.Kind() != trusted.CodeKindEntryStub || route_obj.CodeIndex() != route_got.code_index ||
        route_obj.EntryAddr() != route_got.start || direct.route_pc <= route_got.start {
        fail BrokenEntryChain(entry_record: entry)
    }
    if frame.ray.start == 0 || frame.ray.start >= frame.ray.end ||
        frame.ray.cluster_id != frame.roots.owned.cluster_id ||
        u64(frame.ray_maps[1]) >= frame.ray.end - frame.ray.start {
        fail BrokenEntryChain(entry_record: entry)
    }
    ray_pc := frame.ray.start +% u64(frame.ray_maps[1])
    ray_got := vm.CodeMapLookup(ray_pc) else { fail BrokenEntryChain(entry_record: entry) }
    if !FirstGlintFrameMatches(code_table, &ray_got, &frame.ray, trusted.CodeKindSharedStubs, 4, &frame.ray_maps,
        ray_pc, (u64(4) << 28) | u64(frame.ray.code_index)) {
        fail BrokenEntryChain(entry_record: entry)
    }
    lumen_addr := exit.fp - HeliosDefaultHeaderAbove
    lumen_fp := ReadLiveStackWord(&live, lumen_addr) else {
        fail BrokenEntryChain(entry_record: entry)
    }
    closure_word := ReadLiveStackWord(&live, slot_addr) else {
        fail BrokenEntryChain(entry_record: entry)
    }
    if !word.IsObject(closure_word) || word.RefIndex(closure_word) == 0 ||
        lumen_fp != c.lumen_fp || closure_word != vs.ReadFrameCell(lumen_fp, CellCallee) {
        fail BrokenEntryChain(entry_record: entry)
    }
    owned := OwnedHeliosFrame(entry: entry, record: record, lumen_fp: lumen_fp, closure: 0, closure_word: closure_word)
    var counts := try WalkRootsMode(c, vs, code_table, v, none, some(&owned), WalkHeliosPreflight)
    if !visit {
        return counts
    }
    counts = try WalkRootsMode(c, vs, code_table, v, none, some(&owned), WalkHeliosVisit)
    var slot := closure_word
    v.TaggedRoot(mut slot)
    if !word.IsObject(slot) || word.RefIndex(slot) == 0 {
        fail BrokenEntryChain(entry_record: entry)
    }
    if slot != closure_word {
        if !WriteLiveStackWord(&live, slot_addr, slot) {
            fail BrokenEntryChain(entry_record: entry)
        }
    }
    counts.cells += 1
    return counts
}

// The prologue copies the CT1.1 callee into its native home at each of the four collecting sites.
OwnedHeliosFrame.MatchesLumen(&self, vs: &VmStack, code_table: &trusted.CodeTable, bytes: u64): bool {
    code_cell := vs.ReadFrameCell(self.lumen_fp, CellCodeRecord)
    index := DecodeFrameFnIndex(code_cell)
    if code_cell != EncodeLumenCodeCell(index, true) || index >= code_table.CommittedLen() {
        return false
    }
    fn_entry := code_table.GetFunction(index) else { return false }
    argc := vs.ReadFrameCell(self.lumen_fp, CellArgc)
    return fn_entry.Kind() != trusted.CodeKindNative && fn_entry.Kind() != trusted.CodeKindFnWasm &&
        LumenFrameBytes(fn_entry.Arity(), fn_entry.Regs(), argc) == bytes &&
        vs.ReadFrameCell(self.lumen_fp, CellCallee) == self.closure_word
}

HeliosDefaultRoots.OwnedFrame(&self, c: &cx.Cx, snapshot: &vm.CodeMapSnapshot, slots: []word.Value): ?OwnedHeliosFrame {
    if slots.Len() == 0 {
        return none
    }
    // Convert offsets only within this slice. The raw value is used for comparison with the CT1 links.
    floor := u64(raw.Addr(raw.Of(&slots[0])))
    word_bytes := HeliosNativeWordBytes
    count := Trunc[u64](slots.Len())
    if floor % word_bytes != 0 || count > (0xFFFF_FFFF_FFFF_FFFF - floor) / word_bytes {
        return none
    }
    stop := floor + count * word_bytes
    entry := u64(c.entry_top)
    exit := ExitOf(c)
    if (entry & 15) != 0 || entry < floor || entry >= stop || stop - entry < FirstGlintEntrySpan ||
        exit.fp < floor || exit.fp - floor < HeliosDefaultClosureBelow || exit.fp >= entry || entry - exit.fp != FirstGlintEntryRbpGap {
        return none
    }
    // The gap above establishes alignment and bounds the descriptor, caller link and return PC.
    fp := Trunc[int]((exit.fp - floor) / word_bytes)
    ep := Trunc[int]((entry - floor) / word_bytes)
    if slots[fp] != entry || slots[ep + 5] != entry || (slots[ep + 1] | slots[ep + 2] | slots[ep + 3]) != 0 {
        return none
    }
    got := snapshot.Lookup(exit.pc) else { return none }
    _ = self.Locate(&got, exit.pc, slots[fp - 1], exit.fp, floor, entry) else { return none }
    closure := fp - Trunc[int](HeliosDefaultClosureBelow / word_bytes)
    closure_word := slots[closure]
    if !word.IsObject(closure_word) || word.RefIndex(closure_word) == 0 {
        return none
    }
    return some(OwnedHeliosFrame(entry: entry, lumen_fp: slots[fp - 2], closure: closure, closure_word: closure_word, record: EntryRecord(
        caller_vm_sp: slots[ep], prev_entry_top: 0, prev_exit_fp: 0, prev_exit_pc: 0,
        caller_realm: slots[ep + 4], start_rbp: entry, env: slots[ep + 6],
    )))
}
