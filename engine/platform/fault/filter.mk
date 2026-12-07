import native
import std.atomic
import std.runtime
import vm

// The engine's one fault filter (07-security.md 14.2, 14.5; L-106, L-131, L-165, L-237, L-294, L-312, O10), added
// through `runtime.AddFaultFilter` when `octavian` makes a cluster and removed via `runtime.RemoveFaultFilter` on
// teardown (`ReleaseFilter` / `UninstallFilter`), and the fault sinks it writes through: one per live cluster, holding
// the diagnostic handle the cluster options gave (standard error's by default) and the diagnostic buffer preallocated
// for it. Code reachable from `Filter` takes no Io, no lock and allocates nothing (04-agents.md A20, CS46, SX30): it
// reads only the claim table, the lock-free code map snapshot ring (`vm.CodeMapLookup`), and the sinks, all published
// without a lock.

/// The exit status of a claimed fault, distinct from Mk's 101 (18-tooling.md section 1.5; L-131).
export const ClaimedFaultStatus: u32 = 71

/// Fault sinks: slot 0 is the default (standard error's handle, for a claim no cluster registered), and slots 1 up are
/// the live clusters' (a target; 19-architecture.md's 64+ clusters per process).
export const SinkSlots: int = 256

// A sink's cluster word holds the owning cluster's id, 0 when the slot is free (cluster ids start at 1); slot 0 keeps 0.

// 1 while the process fault filter is registered, 0 otherwise; read lock-free by FilterInstalled().
var FilterActive: atomic.Atomic[u32] = atomic.Atomic[u32].New(0)

// Lock-free crash words recording the most recent unclaimed fault whose PC landed inside a published JIT code range
// (07-security.md 14.2, O10). Written only inside `Filter` before passing to Mk's report, or cleared by tests.
var LastCodeFaultValid: atomic.Atomic[u32] = atomic.Atomic[u32].New(0)
var LastCodeFaultPc: atomic.Atomic[u64] = atomic.Atomic[u64].New(0)
var LastCodeFaultClusterCode: atomic.Atomic[u64] = atomic.Atomic[u64].New(0)
var LastCodeFaultOffset: atomic.Atomic[u64] = atomic.Atomic[u64].New(0)

// 1 once the first claimed fault starts its diagnostic, 2 once it is written; a racing claimed fault writes none and
// ends the process only after 2.
var Dying: atomic.Atomic[u32] = atomic.Atomic[u32].New(0)

/// Code-map attribution recorded lock-free for an unclaimed fault whose PC landed in a JIT code range (`O10`).
export struct CodeFaultRecord {
    export pc: u64
    export cluster_id: u32
    export code_index: u32
    export offset: u64
}

// Single audited unsafe helper for `runtime.AddFaultFilter` and `runtime.RemoveFaultFilter` (1 unsafe block).
FaultFilterRegOp(add: bool, old: ?runtime.FilterId): ?runtime.FilterId {
    unsafe "invariant: Filter reads only the lock-free claim table, lock-free vm.CodeMapLookup, atomic crash words, and sinks, waits only on Dying, allocates nothing, and calls only native.WriteDiag/EndProcess (A20, CS46, SX30); AddFaultFilter/RemoveFaultFilter are serialized by ClaimLock (never taken by Filter) so repeated engine create/destroy cycles never leak filters; established by: Filter's body, A20's import test, SX30, and ClaimLock" {
        if add {
            return some(runtime.AddFaultFilter(Filter))
        }
        if id := old {
            runtime.RemoveFaultFilter(id)
        }
        return none
    }
}

/// Adds the process fault filter if not yet installed (or increments its reference count so multiple engines share one
/// registration; L-165, O10), obtaining the default sink's standard-error handle first, outside the filter (L-312 (2)).
/// Pair with `ReleaseFilter()` on engine teardown, or call `UninstallFilter()` to unregister immediately.
export InstallFilter() {
    var g := ClaimLock.Lock()
    defer g.Unlock()
    st := g.Mut()
    if st.filter_id.IsSome() {
        if st.filter_refs < 0xFFFF_FFFF {
            st.filter_refs = st.filter_refs +% 1
        }
        return
    }
    // release; pairs with the acquire load of the handle in EndClaimedFault
    SinkHandle(0).Store(native.StdErrHandle(), atomic.Release)
    st.filter_id = FaultFilterRegOp(true, none)
    st.filter_refs = 1
    // release; pairs with the acquire load in FilterInstalled
    FilterActive.Store(1, atomic.Release)
}

/// Decrements the fault filter reference count and unregisters it via Mk 0.9 `runtime.RemoveFaultFilter` when the last
/// reference ends (`O10`). Returns `true` iff this call removed the process filter.
export ReleaseFilter(): bool {
    var g := ClaimLock.Lock()
    defer g.Unlock()
    st := g.Mut()
    if st.filter_refs == 0 {
        return false
    }
    st.filter_refs = st.filter_refs -% 1
    if st.filter_refs > 0 {
        return false
    }
    old := st.filter_id
    st.filter_id = none
    // release; pairs with the acquire load in FilterInstalled
    FilterActive.Store(0, atomic.Release)
    _ = FaultFilterRegOp(false, old)
    return old.IsSome()
}

/// Immediately unregisters the process fault filter via Mk 0.9 `runtime.RemoveFaultFilter` regardless of reference
/// count (`O10`). Safe to call repeatedly; returns `true` iff a filter was removed.
export UninstallFilter(): bool {
    var g := ClaimLock.Lock()
    defer g.Unlock()
    st := g.Mut()
    old := st.filter_id
    st.filter_id = none
    st.filter_refs = 0
    // release; pairs with the acquire load in FilterInstalled
    FilterActive.Store(0, atomic.Release)
    if old.IsNone() {
        return false
    }
    _ = FaultFilterRegOp(false, old)
    return true
}

/// True while the process's fault filter is installed.
export FilterInstalled(): bool {
    // acquire; pairs with InstallFilter/ReleaseFilter/UninstallFilter release stores
    return FilterActive.Load(atomic.Acquire) != 0
}

/// Reads the last unclaimed JIT code-region fault attribution recorded by `Filter`, if any.
export LastCodeFault(): ?CodeFaultRecord {
    // acquire; pairs with RecordCodeFault's release store
    if LastCodeFaultValid.Load(atomic.Acquire) == 0 {
        return none
    }
    // relaxed; ordered after LastCodeFaultValid's acquire load above
    pc := LastCodeFaultPc.Load(atomic.Relaxed)
    // relaxed; ordered after LastCodeFaultValid's acquire load above
    meta := LastCodeFaultClusterCode.Load(atomic.Relaxed)
    // relaxed; ordered after LastCodeFaultValid's acquire load above
    off := LastCodeFaultOffset.Load(atomic.Relaxed)
    return some(CodeFaultRecord(
        pc: pc,
        cluster_id: Trunc[u32](meta >> 32),
        code_index: Trunc[u32](meta & 0xFFFF_FFFF),
        offset: off,
    ))
}

/// Clears the recorded unclaimed JIT code-region fault attribution.
export ClearLastCodeFault() {
    // release; pairs with LastCodeFault's acquire load
    LastCodeFaultValid.Store(0, atomic.Release)
}

// Lock-free recording of an unclaimed fault whose PC lies inside a published JIT code range.
RecordCodeFault(pc: u64, cr: vm.CodeRange) {
    // relaxed; published by LastCodeFaultValid release store below
    LastCodeFaultPc.Store(pc, atomic.Relaxed)
    meta := (u64(cr.cluster_id) << 32) | u64(cr.code_index)
    // relaxed; published by LastCodeFaultValid release store below
    LastCodeFaultClusterCode.Store(meta, atomic.Relaxed)
    // relaxed; published by LastCodeFaultValid release store below
    LastCodeFaultOffset.Store(pc -% cr.start, atomic.Relaxed)
    // release; pairs with LastCodeFault's acquire load
    LastCodeFaultValid.Store(1, atomic.Release)
}

/// Opens cluster `cluster`'s fault sink (cluster ids are nonzero) with the diagnostic handle its options give, or, with
/// none, standard error's, obtained here at cluster creation and never inside the filter (L-312 (2)). False when the
/// id is 0 or every sink is in use. Takes the claim table's writer lock.
export OpenSink(cluster: u32, handle: ?u64): bool {
    if cluster == 0 {
        return false
    }
    h := if v := handle { v } else { native.StdErrHandle() }
    var g := ClaimLock.Lock()
    defer g.Unlock()
    for i in 1..SinkSlots {
        // relaxed: sink owners change only under ClaimLock, which this task holds
        if SinkCluster(i).Load(atomic.Relaxed) == 0 {
            // relaxed; published by the release store of cluster below
            SinkHandle(i).Store(h, atomic.Relaxed)
            // release; pairs with SinkOf's acquire load
            SinkCluster(i).Store(u64(cluster), atomic.Release)
            return true
        }
    }
    return false
}

/// Closes cluster `cluster`'s fault sink; false when none is open. Takes the claim table's writer lock.
export CloseSink(cluster: u32): bool {
    if cluster == 0 {
        return false
    }
    var g := ClaimLock.Lock()
    defer g.Unlock()
    for i in 1..SinkSlots {
        // relaxed: sink owners change only under ClaimLock, which this task holds
        if SinkCluster(i).Load(atomic.Relaxed) == u64(cluster) {
            // release; pairs with SinkOf's acquire load
            SinkCluster(i).Store(0, atomic.Release)
            return true
        }
    }
    return false
}

// The sink of `cluster`, or the default sink when it has none open; lock-free, for the filter.
SinkOf(cluster: u32): int {
    if cluster != 0 {
        for i in 1..SinkSlots {
            // acquire; pairs with OpenSink's release store, after the handle's
            if SinkCluster(i).Load(atomic.Acquire) == u64(cluster) {
                return i
            }
        }
    }
    return 0
}

// The engine's fault filter (07-security.md 14.2's policy).
// DEFECT MKH-493: on Windows a fault whose pc is in host code never reaches the filters, so 14.6's host-code case
// takes the OS's path until Mk routes it; Linux routes it here.
Filter(c: &runtime.FaultContext): runtime.FaultAction {
    // Rule 1: a `Stack` fault passes to Mk, which reports the overflow wherever it happened.
    if c.Kind() == runtime.FaultKind.Stack {
        return runtime.FaultAction.Pass
    }
    pc := u64(c.Pc())
    // Wasm / JIT registered hardware-trap sites redirect to their recovery handler PC with `TrapKind` in
    // register 0 (`rax` on x86-64) before claimed-address termination (`plan/W1.md`, `L-677`).
    if c.Kind() == runtime.FaultKind.Access || c.Kind() == runtime.FaultKind.Illegal {
        if trap := LookupTrapSite(pc) {
            var next := *c
            next.SetPc(Trunc[uint](trap.handler_pc))
            next.SetReg(0, u64(trap.kind))
            return runtime.FaultAction.Resume(ctx: next)
        }
    }
    // Rule 1: a fault at a claimed address outside the trap table ends the process with status 71 whatever its pc (L-237).
    hit := Lookup(u64(c.Addr())) else {
        // An unclaimed fault whose pc is inside a published JIT code range records its code object lock-free in the
        // crash words before passing to Mk's report (07-security.md 14.2, O10).
        if cr := vm.CodeMapLookup(pc) {
            RecordCodeFault(pc, cr)
        }
        return runtime.FaultAction.Pass
    }
    EndClaimedFault(u64(c.Addr()), pc, hit)
    // Reached only if the OS refused to end the process: Mk's report then ends it with 101.
    return runtime.FaultAction.Pass
}

// Rule 2: writes the diagnostic with one write to the claim's sink and ends the process with status 71 (SX29).
EndClaimedFault(addr: u64, pc: u64, hit: ClaimHit) {
    // acq_rel on success, acquire on failure; pairs with a racing EndClaimedFault's compare-exchange; the first claimed
    // fault alone fills a sink's buffer
    first := Dying.CompareExchange(0, 1, atomic.AcqRel, atomic.Acquire)
    if first.ok {
        sink := SinkOf(hit.cluster)
        n := FormatDiag(sink, addr, pc, hit)
        // acquire; pairs with OpenSink's or InstallFilter's store of the handle
        native.WriteDiag(SinkHandle(sink).Load(atomic.Acquire), SinkDiag(sink), n)
        // release; pairs with a racing fault's acquire load below: the diagnostic is written
        Dying.Store(2, atomic.Release)
    } else {
        // A racing claimed fault waits on this one-shot flag, no lock, until the diagnostic is written, so the
        // process never ends before it (SX29).
        // acquire; pairs with the winner's release store of 2
        for Dying.Load(atomic.Acquire) != 2 {
            atomic.Pause()
        }
    }
    native.EndProcess(ClaimedFaultStatus)
}

RegionName(k: ClaimKind): str {
    return match k {
        .CageObject { "cage-object" }
        .CageData { "cage-data" }
        .VmStack { "vm-stack" }
    }
}

// Formats the diagnostic of a claimed fault into sink `sink`'s buffer and returns its length (07-security.md 14.2 rule
// 2, O10): the fault address, the pc, the code object from `vm.CodeMapLookup(pc)` (`<cluster>:<code_index>+0x<off>`
// or `none`), the claimed region, the cluster and the agent. No cage contents; the access kind is omitted, since Mk's
// fault context does not carry it. Private: only the dying filter fills a sink's buffer (words.mk's SinkDiag), and the
// module's tests.
FormatDiag(sink: int, addr: u64, pc: u64, hit: ClaimHit): int {
    var w := DiagWriter(sink: sink, n: 0, word: 0)
    w.Text("octavian: fault at a claimed address, exit 71: addr=")
    w.Hex(addr)
    w.Text(" pc=")
    w.Hex(pc)
    w.Text(" code=")
    if cr := vm.CodeMapLookup(pc) {
        w.Dec(cr.cluster_id)
        w.Byte(58)
        w.Dec(cr.code_index)
        w.Byte(43)
        w.HexShort(pc -% cr.start)
    } else {
        w.Text("none")
    }
    w.Text(" region=")
    w.Text(RegionName(hit.kind))
    w.Text(" cluster=")
    w.Dec(hit.cluster)
    w.Text(" agent=")
    if hit.agent == NoAgent {
        w.Text("none")
    } else {
        w.Dec(hit.agent)
    }
    w.Text("\n")
    return w.Finish()
}

// Appends bytes to a sink's diagnostic buffer, a word at a time; bytes past its end are dropped.
struct DiagWriter {
    sink: int
    n: int
    word: u64
}

DiagWriter.Byte(mut self, b: u8) {
    if self.n >= DiagWords * 8 {
        return
    }
    self.word |= u64(b) << (Cast[u64](self.n & 7) * 8)
    self.n += 1
    if (self.n & 7) == 0 {
        // relaxed; the same thread hands the buffer to the OS after it is filled
        SinkDiagWord(self.sink, (self.n >> 3) - 1).Store(self.word, atomic.Relaxed)
        self.word = 0
    }
}

DiagWriter.Text(mut self, s: str) {
    for b in s.AsBytes() {
        self.Byte(b)
    }
}

DiagWriter.Hex(mut self, v: u64) {
    self.Text("0x")
    var shift: u64 = 64
    for shift > 0 {
        shift -= 4
        d := Trunc[u8]((v >> shift) & 0xF)
        self.Byte(if d < 10 { 48 + d } else { 87 + d })
    }
}

DiagWriter.HexShort(mut self, v: u64) {
    self.Text("0x")
    var started := false
    var shift: u64 = 64
    for shift > 0 {
        shift -= 4
        d := Trunc[u8]((v >> shift) & 0xF)
        if d != 0 || started || shift == 0 {
            started = true
            self.Byte(if d < 10 { 48 + d } else { 87 + d })
        }
    }
}

DiagWriter.Dec(mut self, v: u32) {
    var digits: [10]u8 = [0; 10]
    var k := 0
    var x := v
    for {
        digits[k] = 48 + Trunc[u8](x % 10)
        k += 1
        x /= 10
        if x == 0 {
            break
        }
    }
    for k > 0 {
        k -= 1
        self.Byte(digits[k])
    }
}

// Stores the last partial word and returns the length.
DiagWriter.Finish(mut self): int {
    if (self.n & 7) != 0 {
        // relaxed; as in Byte
        SinkDiagWord(self.sink, self.n >> 3).Store(self.word, atomic.Relaxed)
    }
    return self.n
}
