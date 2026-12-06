// Why: GC root walking must traverse both VM-stack native markers and native-stack entry/exit records safely without dereferencing forged pointers.
// What: `NativeMarker`, `VmStack.ReadNativeMarker`, `ExitRecord`, `ExitOf`, `EntryRecord`, `EntryRecordPrefixBytes`, and `EntryRecord.SavedExit`.
// How: bounds-checks every `EntryRecord` read against the running task's live committed stack `[sp, top)` before performing an `unsafe` read.

import cx
import std.raw
import stdrt = std.runtime

/// A native marker frame's two link cells (CT1.2): cell 0, the previous record's base on the VM stack, and cell 2,
/// the address of the activation's entry record. Cell 1 is the marker tag.
export struct NativeMarker {
    /// Cell 0: the base of the VM-stack record below the marker (`cx.lumen_fp` at its push).
    export caller_vm_sp: u64
    /// Cell 2: the trusted address of the entry record of the activation the marker stands for.
    export entry_record: u64
}

/// Reads the native marker frame at `fp` (CT1.2). The caller has checked cell 1's marker tag.
export VmStack.ReadNativeMarker(&self, fp: u64): NativeMarker {
    return NativeMarker(
        caller_vm_sp: self.ReadFrameCell(fp, CellCallerVmSp),
        entry_record: self.ReadFrameCell(fp, CellReturnState),
    )
}

/// An exit record (CT1.4): the frame base and return pc of the innermost native JIT frame of an activation, from which
/// a walk of that activation's frames starts. The current activation's is in `cx`; an enclosing one's is saved in the
/// entry record of the activation nested in it.
export struct ExitRecord {
    /// The frame base (`rbp`) of the activation's innermost native frame.
    export fp: u64
    /// The return pc of the call that left it.
    export pc: u64
}

/// The innermost activation's exit record, from `cx` (CT1.4).
export ExitOf(c: &cx.Cx): ExitRecord {
    return ExitRecord(fp: u64(c.exit_fp), pc: u64(c.exit_pc))
}

/// An entry record's fixed prefix: seven 8-byte words in this order, pushed by the entry stub
/// when Mk enters an activation, and linked from `cx.entry_top`. The field order is the layout: `mem.OffsetOf` gives
/// 0, 8, ..., 48, checked by this module's tests.
export struct EntryRecord {
    /// The caller's `vm_sp` when the activation was entered.
    export caller_vm_sp: u64
    /// The previous `cx.entry_top`: the entry record of the enclosing activation, or 0.
    export prev_entry_top: u64
    /// The previous `cx.exit_fp`, which the nested activation overwrites and the entry stub restores.
    export prev_exit_fp: u64
    /// The previous `cx.exit_pc`, restored with it.
    export prev_exit_pc: u64
    /// The caller's `cx.realm`.
    export caller_realm: u64
    /// The frame base (`rbp`) the activation started with, where a walk of its frames stops.
    export start_rbp: u64
    /// The live `Env` address lent to this activation. Stack walks treat it as an opaque word.
    export env: u64
}

/// Bytes of an entry record's fixed prefix, before the saved callee-saved registers.
export const EntryRecordPrefixBytes: u64 = 56

/// The exit record of the enclosing activation, saved in this entry record (CT1.4).
export EntryRecord.SavedExit(&self): ExitRecord {
    return ExitRecord(fp: self.prev_exit_fp, pc: self.prev_exit_pc)
}

/// Reads the entry record's prefix at `addr` (CT1.4), or none when `addr` is not 8-byte aligned or the prefix does not
/// lie whole in the live part of the running task's stack, between its stack pointer and its top. The entry stub pushes
/// a record in the frame of an activation still running below the walk, so a real one always lies there; a word safe code
// stored in `cx.entry_top` or a marker's cell 2 that points anywhere else is refused before any read.
// OCT: cross-task scanning of a parked agent and carrier-stack walking under a route-4 entry require
// the agent's own stack bounds from an unforgeable trusted source.
ReadEntryRecord(addr: u64): ?EntryRecord {
    live := RunningStack() else { return none }
    return live.ReadEntryRecord(addr)
}

LiveTaskStack.ReadEntryRecord(&self, addr: u64): ?EntryRecord {
    if !self.Contains(addr, EntryRecordPrefixBytes) {
        return none
    }
    unsafe "invariant: [addr, addr + EntryRecordPrefixBytes) is 8-byte aligned and inside the running task's committed live stack, and every bit pattern is a valid EntryRecord; established by: RunningStack and Contains" {
        return some(raw.Read[EntryRecord](raw.FromAddr[EntryRecord](Trunc[uint](addr))))
    }
}

struct LiveTaskStack {
    sp: u64
    top: u64
}

RunningStack(): ?LiveTaskStack {
    // The stack pointer is the low bound plus what remains: `[sp, hi)` is the live stack, committed on every target,
    // where `[lo, sp)` may hold a Windows slot's decommitted pages and its moved guard page.
    remaining := u64(stdrt.StackRemaining())
    (lo, hi) := stdrt.StackBounds()
    bottom := u64(lo)
    top := u64(hi)
    if remaining == 0 || top <= bottom || remaining >= top - bottom {
        return none
    }
    return some(LiveTaskStack(sp: bottom + remaining, top: top))
}

LiveTaskStack.Contains(&self, addr: u64, bytes: u64): bool {
    return (addr & 7) == 0 && addr >= self.sp && addr < self.top && bytes <= self.top - addr
}
