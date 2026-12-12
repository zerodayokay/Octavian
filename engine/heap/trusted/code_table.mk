// Why: interpreter, native, JIT, RegExp, and Wasm function dispatch requires a cluster-wide trusted table mapping 28-bit indices to code kinds and entry addresses.
// What: CodeTableEntry, CodeObjectReservation, CodeTable, CodeKind* constants, and entry-packing/allocation/patching helpers.
// How: stores 16-byte entries in a power-of-two masked TrustedTable paired with FnStateTable, commits code blocks under the cluster code lock with optional block hooks, and reserves VerifyCap/JIT entropy binding.

import oct_base.bits
import oct_base.hash
import oct_platform.vm
import cage
import std.atomic
import std.mem

/// Default maximum reserved entries in a cluster's code table (2^20 entries).
export const DefaultCodeTableMaxEntries: u32 = 1_048_576

/// Default initial committed entries in a cluster's code table (power of two).
export const DefaultCodeTableInitEntries: u32 = 1024

/// Maximum code-table entries representable in a 28-bit frame descriptor index.
export const MaxCodeTableEntries: u32 = 268_435_456

/// Default number of indices handed out per code-index block under the cluster's code lock.
export const CodeIndexBlockSize: u32 = 256

/// Code-table entry kind: free / unoccupied slot (SX8).
export const CodeKindFree: u8 = 0

/// Function-entry kind: Ray interpreter bytecode (addr 0 before first install).
export const CodeKindRay: u8 = 1

/// Function-entry kind: native builtin, host function, bound function, or proxy (addr 0 before first install).
export const CodeKindNative: u8 = 2

/// Function-entry kind: function currently tiered to Glint baseline code.
export const CodeKindFnGlint: u8 = 3

/// Function-entry kind: function currently tiered to Helios O1 Fast code.
export const CodeKindFnHeliosO1: u8 = 4

/// Function-entry kind: function currently tiered to Helios O2 Peak code.
export const CodeKindFnHeliosO2: u8 = 5

/// Function-entry kind: WebAssembly function entry reservation.
export const CodeKindFnWasm: u8 = 6

/// Code-object entry kind: Glint baseline function code object.
export const CodeKindGlintFn: u8 = 7

/// Code-object entry kind: Helios O1/O2 optimized function code object.
export const CodeKindHeliosFn: u8 = 8

/// Code-object entry kind: Helios OSR loop-entry code object.
export const CodeKindHeliosOsr: u8 = 9

/// Code-object entry kind: compiled IC machine stub template.
export const CodeKindIcStub: u8 = 10

/// Code-object entry kind: cluster runtime-to-JIT entry stub.
export const CodeKindEntryStub: u8 = 11

/// Code-object entry kind: shared deopt exit continuation stub.
export const CodeKindExitContinuation: u8 = 12

/// Code-object entry kind: per-(cluster, region) shared stubs chunk.
export const CodeKindSharedStubs: u8 = 13

/// Code-object entry kind: compiled RegExp code object.
export const CodeKindRegex: u8 = 14

/// Code-object entry kind: WebAssembly compiled code object reservation.
export const CodeKindWasmFn: u8 = 15

/// Bit mask for the 4-bit code kind field in CodeTableEntry.kind_word.
export const CodeKindMask: u64 = 0xF

/// Bit mask for the 28-bit code-object index field (2^28 cap).
export const CodeIndexMask: u32 = 0x0FFF_FFFF

/// Returns true iff `kind` is the free-entry sentinel kind (SX8).
export IsFreeCodeKind(kind: u8): bool {
    return kind == CodeKindFree
}

/// Returns true iff `kind` names a function entry (Ray, native, or any tier of generated code).
export IsFunctionCodeKind(kind: u8): bool {
    return kind >= CodeKindRay && kind <= CodeKindFnWasm
}

/// Returns true iff `kind` names a code-object entry (GlintFn..WasmFn).
export IsCodeObjectKind(kind: u8): bool {
    return kind >= CodeKindGlintFn && kind <= CodeKindWasmFn
}

/// Packs kind (bits 0..3), code-object index (bits 4..31), arity A (bits 32..47), and register count R (bits 48..63)
/// into the 64-bit kind word of a CodeTableEntry.
export PackCodeKindWord(kind: u8, code_index: u32, arity: u16, regs: u16): u64 {
    return u64(kind & 0xF) | (u64(code_index & CodeIndexMask) << 4) | (u64(arity) << 32) | (u64(regs) << 48)
}

/// Fixed 16-byte code-table entry in trusted space: a kind word and an address word.
export struct CodeTableEntry {
    /// Offset 0: packed kind (4 bits), code-object index (28 bits), declared arity A (16 bits), and register count R (16 bits).
    export kind_word: u64
    /// Offset 8: entry address of the function's current code or code object (0 for Ray/Native before first install).
    export addr: u64
}

/// Free code-table entry sentinel stored in every unoccupied or freed slot (SX8).
export const FreeCodeEntry: CodeTableEntry = CodeTableEntry(kind_word: 0, addr: 0)

/// Byte size of CodeTableEntry (16 bytes: kind word + address word).
export const CodeTableEntrySize: int = SizeOf[CodeTableEntry]()

/// Byte offset of CodeTableEntry.kind_word (0).
export const OffCodeKindWord: int = mem.OffsetOf[CodeTableEntry]("kind_word")

/// Byte offset of CodeTableEntry.addr (8).
export const OffCodeAddr: int = mem.OffsetOf[CodeTableEntry]("addr")

/// Constructs a function CodeTableEntry with kind, address, code-object index, arity A, and register count R.
export MakeFunctionEntry(kind: u8, addr: u64, code_index: u32, arity: u16, regs: u16): CodeTableEntry {
    return CodeTableEntry(
        kind_word: PackCodeKindWord(kind, code_index, arity, regs),
        addr: addr,
    )
}

/// Constructs a code-object CodeTableEntry with kind, its own code-object index, and entry address.
export MakeCodeObjectEntry(kind: u8, code_index: u32, addr: u64): CodeTableEntry {
    return CodeTableEntry(
        kind_word: PackCodeKindWord(kind, code_index, 0, 0),
        addr: addr,
    )
}

/// Returns the 4-bit code kind from this entry's kind word.
export CodeTableEntry.Kind(&self): u8 {
    return Trunc[u8](self.kind_word & CodeKindMask)
}

/// Returns the 28-bit code-object index stored in this entry's kind word.
export CodeTableEntry.CodeIndex(&self): u32 {
    return Trunc[u32]((self.kind_word >> 4) & u64(CodeIndexMask))
}

/// Returns the declared parameter count A (Lumen frame cells 8..7+A, CT1, CT8.1).
export CodeTableEntry.Arity(&self): u16 {
    return Trunc[u16]((self.kind_word >> 32) & 0xFFFF)
}

/// Returns the Lumen register count R (Lumen frame cells 8+A..7+A+R, CT1, CT8.1).
export CodeTableEntry.Regs(&self): u16 {
    return Trunc[u16]((self.kind_word >> 48) & 0xFFFF)
}

/// Returns the entry address word.
export CodeTableEntry.EntryAddr(&self): u64 {
    return self.addr
}

/// Returns true iff this entry is free.
export CodeTableEntry.IsFree(&self): bool {
    return IsFreeCodeKind(self.Kind())
}

/// Returns true iff this entry is a valid function entry.
export CodeTableEntry.IsFunction(&self): bool {
    return IsFunctionCodeKind(self.Kind())
}

/// Returns true iff this entry is a valid code-object entry.
export CodeTableEntry.IsCodeObject(&self): bool {
    return IsCodeObjectKind(self.Kind())
}

/// A pending code object of an exclusive staged table. Pass the token to the staged installer and its index to the compiler.
export struct CodeObjectReservation {
    owner: u64
    index: u32
    kind: u8
}

/// The code-object index for a descriptor and its relocation records.
export CodeObjectReservation.Index(&self): u32 {
    return self.index
}

// A private pending entry has free kind and no address. Its kind word distinguishes it from a vacant or retired slot.
PendingCodeObject(kind: u8): CodeTableEntry {
    return CodeTableEntry(kind_word: u64(kind) << 4, addr: 0)
}

struct CodeLockState {
    next_index: u32
    committed_blocks: u32
    block_size: u32
    adapters_patched: bool
    enter_ray_addr: u64
    enter_native_addr: u64
    on_index_block: ?fn(uint, u32): bool
    hook_ctx: uint
}

struct ClusterJitEntropy {
    object_reservation: vm.ReservationHandle
    seed: ?hash.Secret
}

/// Cluster-wide code table in trusted space backed by vm.TrustedTable[CodeTableEntry] (CT8.1, C2, C14, SX8), with
/// the function state records of its Ray-kind function entries at the same indexes.
/// Index allocation, block commits, state-record commits, tier updates, and adapter patching are serialized under
/// the cluster's code lock.
export linear view struct CodeTable {
    table: vm.TrustedTable[CodeTableEntry]
    prepared: bool
    fn_states: FnStateTable
    jit_entropy: ?ClusterJitEntropy
    // lock cluster's code lock
    code_lock: atomic.Spin[CodeLockState]
}

/// Reserves and initializes a cluster's CodeTable with power-of-two `max_entries` and `init_entries` (C14, SX8).
export CodeTable.New(max_entries: u32, init_entries: u32): vm.Error!CodeTable {
    return try NewCodeTable(max_entries, init_entries, false)
}

/// Opt in to the CT8.8 selector format. This table supports function creation and pending reservations.
/// The live installer must supply the checked map transaction before it may publish compiled tiers.
export CodeTable.NewPrepared(max_entries: u32, init_entries: u32): vm.Error!CodeTable {
    return try NewCodeTable(max_entries, init_entries, true)
}

NewCodeTable(max_entries: u32, init_entries: u32, prepared: bool): vm.Error!CodeTable {
    if max_entries == 0 || max_entries > MaxCodeTableEntries || !bits.IsPowerOfTwo(u64(max_entries)) {
        fail vm.Misaligned
    }
    if init_entries == 0 || init_entries > max_entries || !bits.IsPowerOfTwo(u64(init_entries)) {
        fail vm.Misaligned
    }
    tbl := try vm.TrustedTable[CodeTableEntry].New(max_entries, init_entries, FreeCodeEntry)
    onerr tbl.Release()
    states := try FnStateTable.New(max_entries, init_entries)
    blk_sz := if init_entries < CodeIndexBlockSize { init_entries } else { CodeIndexBlockSize }
    state := CodeLockState(
        next_index: 0,
        committed_blocks: 0,
        block_size: blk_sz,
        adapters_patched: false,
        enter_ray_addr: 0,
        enter_native_addr: 0,
        on_index_block: none,
        hook_ctx: 0,
    )
    return CodeTable(
        table: tbl,
        prepared: prepared,
        fn_states: states,
        jit_entropy: none,
        code_lock: atomic.Spin[CodeLockState].New(state),
    )
}

/// The function state records at this table's function indexes: lock-free reads (`Get`, `Verified`). The
/// verifier's image read and its one store go through the table's VerifyCap (`NewWithVerifyCap`).
export CodeTable.States(&self): &FnStateTable from self {
    return &self.fn_states
}

/// Makes a table as New does, with its one VerifyCap: the root keeps the token and hands it to
/// lumen/verify's VerifyAndPublish alone, and releases the table with it (`ReleaseWithVerifyCap`). A table made by
/// New has none, so no record of it is ever verified.
export CodeTable.NewWithVerifyCap(max_entries: u32, init_entries: u32): vm.Error!(table: CodeTable, cap: VerifyCap) {
    var ct := try CodeTable.New(max_entries, init_entries)
    cap := ct.fn_states.MintCap()
    return (table: ct, cap: cap)
}

/// The staged selector table with the same sole verifier token as `NewWithVerifyCap`.
export CodeTable.NewPreparedWithVerifyCap(max_entries: u32, init_entries: u32): vm.Error!(table: CodeTable, cap: VerifyCap) {
    var ct := try CodeTable.NewPrepared(max_entries, init_entries)
    cap := ct.fn_states.MintCap()
    return (table: ct, cap: cap)
}

/// Binds the root's one JIT entropy result, including refusal, to the issuing table and its owned Cage.
/// Only the cluster creator has the matching VerifyCap and an exclusive Cage loan at once.
export CodeTable.BindClusterJitEntropy(mut self, cap: &VerifyCap, c: mut cage.Cage, seed: ?hash.Secret): bool {
    if !self.prepared || self.jit_entropy.IsSome() || !self.fn_states.Owns(cap) || c.ClusterId() == 0 || c.ObjBase() == 0 {
        return false
    }
    // The live function-state reservation is unique among issuers. The Cage keeps this mark
    // across moves, and a fresh Cage starts unmarked even if an address and epoch repeat.
    if !c.BindJitEntropyIssuer(self.fn_states.base) {
        return false
    }
    self.jit_entropy = some(ClusterJitEntropy(object_reservation: c.ObjHandle(), seed: seed))
    return true
}

/// The issuing prepared table's seed, available only for its original live Cage.
export CodeTable.ClusterJitSeed(&self, c: &cage.Cage): ?hash.Secret {
    if !self.prepared || !c.HasJitEntropyIssuer(self.fn_states.base) {
        return none
    }
    entropy := self.jit_entropy else { return none }
    original := entropy.object_reservation
    current := c.ObjHandle()
    if original.epoch != current.epoch || original.slot != current.slot ||
        original.cluster_id != current.cluster_id || original.base != current.base {
        return none
    }
    seed := entropy.seed else { return none }
    return if (seed.k0 | seed.k1) == 0 { none } else { some(seed) }
}

/// Registers the cluster's `on_index_block` callback invoked under the code lock whenever a new index block
/// is committed by any allocation path.
export CodeTable.SetBlockHook(mut self, on_block: ?fn(uint, u32): bool, hook_ctx: uint) {
    var g := self.code_lock.Lock()
    defer g.Unlock()
    g.Mut().on_index_block = on_block
    g.Mut().hook_ctx = hook_ctx
}

/// Returns the currently published power-of-two committed entry count.
export CodeTable.CommittedLen(&self): u32 {
    return self.table.CommittedLen()
}

/// Returns the maximum reserved entry capacity.
export CodeTable.MaxLen(&self): u32 {
    return self.table.MaxLen()
}

/// Returns the base address of slot 0 in trusted space for generated code (`cx.code_table`).
export CodeTable.TableBase(&self): u64 {
    return self.table.EntryAddr(0)
}

/// Returns true iff this table uses the CT8.8 prepared selector format rather than exclusive staged entries.
export CodeTable.IsPrepared(&self): bool {
    return self.prepared
}

/// Returns the number of index blocks committed under the cluster's code lock.
export CodeTable.CommittedBlocks(&self): u32 {
    var g := self.code_lock.Lock()
    defer g.Unlock()
    return g.Ref().committed_blocks
}

/// Returns the next entry index that will be allocated.
export CodeTable.AllocatedCount(&self): u32 {
    var g := self.code_lock.Lock()
    defer g.Unlock()
    return g.Ref().next_index
}

/// Reads a masked slot. Prepared code objects also require an exact index.
export CodeTable.GetRaw(&self, index: u32): CodeTableEntry {
    if self.prepared {
        return self.ReadPreparedEntry(index)
    }
    entry := self.table.Get(index)
    return if entry.IsFree() { FreeCodeEntry } else { entry }
}

/// Reads a function entry at the masked index, returning none if the masked slot is free
/// or holds a code-object entry.
export CodeTable.GetFunction(&self, index: u32): ?CodeTableEntry {
    entry := if self.prepared { self.ReadPreparedEntry(index) } else { self.table.Get(index) }
    if !entry.IsFunction() {
        return none
    }
    return some(entry)
}

/// Reads a code-object entry. Prepared mode requires the exact committed index
/// and matching selector. Exclusive staged mode uses the masked slot.
export CodeTable.GetCodeObject(&self, index: u32): ?CodeTableEntry {
    if self.prepared {
        return self.ReadPreparedCodeObject(index)
    }
    entry := self.table.Get(index)
    if !entry.IsCodeObject() {
        return none
    }
    return some(entry)
}

/// Reads an entry of `expected_kind` (C2, SX8 rules 3 and 4). A free or mismatched kind returns none.
/// Prepared code objects require an exact index.
export CodeTable.GetByKind(&self, index: u32, expected_kind: u8): ?CodeTableEntry {
    if expected_kind == CodeKindFree {
        return none
    }
    entry := if self.prepared { self.ReadPreparedEntry(index) } else { self.table.Get(index) }
    if entry.Kind() != expected_kind {
        return none
    }
    return some(entry)
}

CodeTable.ValidFunctionArgs(&self, kind: u8, addr: u64, code_index: u32): bool {
    if self.prepared {
        return IsAdapterKind(kind) && addr == 0 && code_index == 0
    }
    if !IsFunctionCodeKind(kind) || code_index > CodeIndexMask {
        return false
    }
    // Only Ray and Native entries may carry addr == 0 (before first install).
    if kind != CodeKindRay && kind != CodeKindNative && addr == 0 {
        return false
    }
    return true
}

AllocCodeSlotLocked(
    table: &vm.TrustedTable[CodeTableEntry],
    st: mut CodeLockState,
    on_block: ?fn(uint, u32): bool,
    hook_ctx: uint,
): vm.Error!u32 {
    idx := st.next_index
    cur_len := table.CommittedLen()
    if idx >= cur_len {
        _ = try table.GrowZeroed()
    }
    eff_hook := if !on_block.IsNone() { on_block } else { st.on_index_block }
    eff_ctx := if !on_block.IsNone() { hook_ctx } else { st.hook_ctx }
    needed_blocks := (idx / st.block_size) +% 1
    if needed_blocks > st.committed_blocks {
        var b := st.committed_blocks
        for b < needed_blocks {
            if cb := eff_hook {
                if !cb(eff_ctx, b) {
                    fail OutOfMemory
                }
            }
            b = b +% 1
            st.committed_blocks = b
        }
    }
    st.next_index = idx +% 1
    return idx
}

/// Writes function entry `entry` at a fresh index under the held code lock and, for a Ray-kind entry, its function
/// state record naming `image` at the same index first. If the record's commit fails the entry stays
/// free and its index is never handed out.
AddFunctionLocked(
    table: &vm.TrustedTable[CodeTableEntry],
    states: mut FnStateTable,
    prepared: bool,
    st: mut CodeLockState,
    entry: CodeTableEntry,
    image: ImageRef,
    on_block: ?fn(uint, u32): bool,
    hook_ctx: uint,
): vm.Error!u32 {
    // Native adapters have no bytecode parameters or registers.
    if prepared && entry.Kind() == CodeKindNative && (entry.Arity() != 0 || entry.Regs() != 0) {
        fail vm.RangeError
    }
    idx := try AllocCodeSlotLocked(table, st, on_block, hook_ctx)
    if entry.Kind() == CodeKindRay {
        try states.Install(idx, image)
    }
    if prepared {
        addr := PreparedAdapterAddr(&*st, entry.Kind())
        PreparedSlot(table, table.EntryAddr(idx)).InitFunction(entry.Kind(), addr, entry.Arity(), entry.Regs())
    } else {
        _ = table.Set(idx, entry)
    }
    return idx
}

/// Allocates a function entry under the cluster's code lock with explicit kind, address, code-object index, A, and R.
export CodeTable.AllocFunction(
    mut self,
    kind: u8,
    addr: u64,
    code_index: u32,
    arity: u16,
    regs: u16,
): vm.Error!u32 {
    if !self.ValidFunctionArgs(kind, addr, code_index) {
        fail vm.RangeError
    }
    var g := self.code_lock.Lock()
    defer g.Unlock()
    entry := MakeFunctionEntry(kind, addr, code_index, arity, regs)
    return try AddFunctionLocked(&self.table, mut self.fn_states, self.prepared, g.Mut(), entry, NoImage, none, 0)
}

/// Allocates a function entry under the cluster's code lock, invoking `on_block(hook_ctx, block_id)` whenever
/// a new index block is committed.
export CodeTable.AllocFunctionWithHook(
    mut self,
    kind: u8,
    addr: u64,
    code_index: u32,
    arity: u16,
    regs: u16,
    on_block: ?fn(uint, u32): bool,
    hook_ctx: uint,
): vm.Error!u32 {
    if !self.ValidFunctionArgs(kind, addr, code_index) {
        fail vm.RangeError
    }
    var g := self.code_lock.Lock()
    defer g.Unlock()
    entry := MakeFunctionEntry(kind, addr, code_index, arity, regs)
    return try AddFunctionLocked(&self.table, mut self.fn_states, self.prepared, g.Mut(), entry, NoImage, on_block, hook_ctx)
}

/// Allocates a Ray-kind function entry with address 0 (or EnterRay after first install) and its function state
/// record naming `image`.
CodeTable.AllocRay(mut self, image: ImageRef, arity: u16, regs: u16): vm.Error!u32 {
    var g := self.code_lock.Lock()
    defer g.Unlock()
    addr := if g.Ref().adapters_patched { g.Ref().enter_ray_addr } else { 0 }
    entry := MakeFunctionEntry(CodeKindRay, addr, 0, arity, regs)
    return try AddFunctionLocked(&self.table, mut self.fn_states, self.prepared, g.Mut(), entry, image, none, 0)
}

/// Allocates a Ray-kind function entry with A and R and its function state record with the null code pointer: a
/// body built at its first call, or one whose image comes later.
export CodeTable.AllocRayFunction(mut self, arity: u16, regs: u16): vm.Error!u32 {
    return try self.AllocRay(NoImage, arity, regs)
}

/// Makes a Lumen function: a Ray-kind function entry with A and R and, at the same index, its function state
/// record naming a trusted copy of `image`, the code record's image as `oct_front.lumen` lays it out, unverified
/// One index names both; frame cell 1 and every closure of the function hold it.
/// On failure nothing stays allocated (a failed record commit leaves only a free entry, never handed out).
export CodeTable.AllocLumenFunction(
    mut self,
    store: &ClusterTrustedAlloc,
    image: []u8,
    arity: u16,
    regs: u16,
): OutOfMemory!u32 {
    copy := try CopyImage(store, image)
    return self.AllocRay(copy, arity, regs) else {
        self.fn_states.FreeImage(store, copy)
        fail OutOfMemory
    }
}

/// Allocates a Native-kind function entry (builtin, host, bound, proxy) with address 0 (or EnterNative after first install).
export CodeTable.AllocNativeFunction(mut self): vm.Error!u32 {
    var g := self.code_lock.Lock()
    defer g.Unlock()
    addr := if g.Ref().adapters_patched { g.Ref().enter_native_addr } else { 0 }
    entry := MakeFunctionEntry(CodeKindNative, addr, 0, 0, 0)
    return try AddFunctionLocked(&self.table, mut self.fn_states, self.prepared, g.Mut(), entry, NoImage, none, 0)
}

/// Allocates a code-object entry for an exclusive staged install.
export CodeTable.AllocCodeObject(mut self, kind: u8, addr: u64): vm.Error!u32 {
    if self.prepared || !IsCodeObjectKind(kind) || addr == 0 {
        fail vm.RangeError
    }
    var g := self.code_lock.Lock()
    defer g.Unlock()
    idx := try AllocCodeSlotLocked(&self.table, g.Mut(), none, 0)
    _ = self.table.Set(idx, MakeCodeObjectEntry(kind, idx, addr))
    return idx
}

/// Reserves an index under the same lock and block hook as other code-table allocations. The entry reads as free
/// until the checked install commits. The token is for the lifetime of this table.
export CodeTable.ReserveCodeObject(mut self, kind: u8): vm.Error!CodeObjectReservation {
    if self.prepared || !IsCodeObjectKind(kind) {
        fail vm.RangeError
    }
    var g := self.code_lock.Lock()
    defer g.Unlock()
    index := try AllocCodeSlotLocked(&self.table, g.Mut(), none, 0)
    _ = self.table.Set(index, PendingCodeObject(kind))
    return CodeObjectReservation(owner: self.table.EntryAddr(0), index: index, kind: kind)
}

CodeTable.OwnsCodeObject(&self, st: &CodeLockState, r: CodeObjectReservation): bool {
    return !self.prepared && r.owner == self.table.EntryAddr(0) && r.index < st.next_index && IsCodeObjectKind(r.kind)
}

CodeTable.PendingCodeObjectLocked(&self, st: &CodeLockState, r: CodeObjectReservation): bool {
    return self.OwnsCodeObject(st, r) && self.table.Get(r.index).kind_word == PendingCodeObject(r.kind).kind_word
}

/// Tests a reservation from this table before placement. Takes the code lock, so call before taking a code-space lock.
export CodeTable.HasCodeObjectReservation(&self, r: CodeObjectReservation, kind: u8): bool {
    var g := self.code_lock.Lock()
    defer g.Unlock()
    return r.kind == kind && self.PendingCodeObjectLocked(g.Ref(), r)
}

/// Cancels a pending reservation. Its index is never reused before code GC (CT8.5).
export CodeTable.CancelCodeObjectReservation(mut self, r: CodeObjectReservation): bool {
    var g := self.code_lock.Lock()
    defer g.Unlock()
    return self.PendingCodeObjectLocked(g.Ref(), r) && self.table.Set(r.index, FreeCodeEntry)
}

/// Writes a reserved entry in an exclusive staged install after checks on the code bytes. Keep the exclusive table
/// borrow through checked map publication and rollback. Live CT8.8 needs its release/acquire entry protocol.
export CodeTable.PublishReservedCodeObject(mut self, r: CodeObjectReservation, addr: u64): bool {
    if self.prepared || addr == 0 {
        return false
    }
    var g := self.code_lock.Lock()
    defer g.Unlock()
    return self.PendingCodeObjectLocked(g.Ref(), r) && self.table.Set(r.index, MakeCodeObjectEntry(r.kind, r.index, addr))
}

/// Updates a staged function entry's tier, entry address and code-object index under the cluster's code lock,
/// preserving its immutable A and R.
export CodeTable.UpdateFunctionTier(
    mut self,
    fn_index: u32,
    new_kind: u8,
    new_addr: u64,
    new_code_index: u32,
): bool {
    if self.prepared || !self.ValidFunctionArgs(new_kind, new_addr, new_code_index) {
        return false
    }
    var g := self.code_lock.Lock()
    defer g.Unlock()
    if fn_index >= g.Ref().next_index {
        return false
    }
    cur := self.table.Get(fn_index)
    if !cur.IsFunction() {
        return false
    }
    updated := MakeFunctionEntry(new_kind, new_addr, new_code_index, cur.Arity(), cur.Regs())
    return self.table.Set(fn_index, updated)
}

/// Patches all existing staged Ray-kind and Native-kind entries whose address is 0 with `enter_ray` and `enter_native`
/// at the cluster's first JIT install under the cluster's code lock.
/// Returns the number of entries patched.
export CodeTable.PatchAdapters(mut self, enter_ray: u64, enter_native: u64): u32 {
    if self.prepared || enter_ray == 0 || enter_native == 0 {
        return 0
    }
    var g := self.code_lock.Lock()
    defer g.Unlock()
    n := g.Ref().next_index
    var patched: u32 = 0
    var i: u32 = 0
    for i < n {
        cur := self.table.Get(i)
        k := cur.Kind()
        if k == CodeKindRay && cur.EntryAddr() == 0 {
            _ = self.table.Set(i, MakeFunctionEntry(CodeKindRay, enter_ray, cur.CodeIndex(), cur.Arity(), cur.Regs()))
            patched = patched +% 1
        } else if k == CodeKindNative && cur.EntryAddr() == 0 {
            _ = self.table.Set(i, MakeFunctionEntry(CodeKindNative, enter_native, cur.CodeIndex(), cur.Arity(), cur.Regs()))
            patched = patched +% 1
        }
        i = i +% 1
    }
    g.Mut().adapters_patched = true
    g.Mut().enter_ray_addr = enter_ray
    g.Mut().enter_native_addr = enter_native
    return patched
}

/// Frees a staged entry by writing FreeCodeEntry under the code lock (SX8 rule 5), and retires a function's
/// state record with it. The index is never handed out again, and the record's image waits for FreeImages, until
/// epoch-based reclamation exists.
export CodeTable.FreeEntry(mut self, index: u32): bool {
    var g := self.code_lock.Lock()
    defer g.Unlock()
    // A live reader may already hold a selector naming this slot. CT8.5 must establish quiescence first.
    if self.prepared || index >= g.Ref().next_index {
        return false
    }
    entry := self.table.Get(index)
    if entry.IsFree() && entry.kind_word != 0 {
        return false
    }
    _ = self.fn_states.Retire(index)
    return self.table.Set(index, FreeCodeEntry)
}

/// Frees every image the function state records hold, live or retired, back to `store`, the cluster allocator
/// that `AllocLumenFunction` copied them into: the cluster's step before `Release` and before its allocator's
/// census, when no frame runs any of them (CT8.5). Returns the images freed.
export CodeTable.FreeImages(mut self, store: &ClusterTrustedAlloc): u32 {
    return self.fn_states.FreeImages(store)
}

/// Releases the CodeTable's entries and function-state reservations for a table without a VerifyCap.
export CodeTable.Release(self) {
    CodeTable(table, prepared, fn_states, jit_entropy: _, code_lock) := self
    _ = prepared
    _ = code_lock
    fn_states.Release()
    table.Release()
}

/// Releases a table made with a VerifyCap, which ends here, so no token outlives its table.
export CodeTable.ReleaseWithVerifyCap(self, cap: VerifyCap) {
    CodeTable(table, prepared, fn_states, jit_entropy: _, code_lock) := self
    _ = prepared
    _ = code_lock
    fn_states.ReleaseWithCap(cap)
    table.Release()
}
