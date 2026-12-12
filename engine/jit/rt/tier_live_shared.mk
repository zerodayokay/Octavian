// One process's JIT code installer shared by every agent's `LiveTierRuntime`.
//
// `vm.CodeSpace` is a process-wide single claim (`CodeSpaceClaim`), and the code map is one process-wide snapshot ring
// published from one range table. A `CodeInstaller` per runtime therefore let only the first agent to get hot JIT at
// all: every other live agent failed `EnsureReady` (the claim was held) and ran Ray forever. A runtime the engine
// names a `LiveSharedCode` installs through that one installer instead. Each agent keeps its own `ClusterCode`
// (chunks, granule maps, `SharedStubs` copies, records), its own base stubs and its own code-table entries; it gives
// back only its own unwind rows, code ranges and chunks when it closes, and the last user releases the installer.

import layout
import oct_exec.runtime
import oct_platform.vm
import std.atomic
import std.raw

/// The shared installer and its user count. Lives at a stable address (the engine's) for as long as any runtime that
/// names it; `inst` changes only when the count moves between 0 and 1, under `users`.
export linear view struct LiveSharedCode {
    // lock shared installer users
    users: atomic.Spin[u32]
    inst: ?CodeInstaller
}

/// An owner with no installer: the first runtime to need one makes it.
export LiveSharedCode.New(): LiveSharedCode {
    return LiveSharedCode(users: atomic.Spin[u32].New(0), inst: none)
}

/// Ends the owner after every runtime naming it closed; releases an installer only a leaked use kept alive.
export LiveSharedCode.Close(self) {
    LiveSharedCode(users: _, inst) := self
    if i := inst {
        i.Release()
    }
}

/// The number of runtimes using the shared installer now.
export LiveSharedCode.Users(&self): u32 {
    var g := self.users.Lock()
    defer g.Unlock()
    return *g.Ref()
}

// Makes the installer in place: its code space and the shim table every region gets, set once before any region.
LiveSharedInit(s: mut LiveSharedCode, out: mut ?layout.CompileError) {
    shims := BuildLiveTierShimTable() else err {
        *out = some(err)
        return
    }
    space := vm.CodeSpace.NewFresh(vm.MaxCodeRegions) else err {
        *out = some(InstSpaceError(err))
        return
    }
    var inst := MakeCodeInstaller(space)
    inst.SetShims(&shims) else err {
        inst.Release()
        *out = some(err)
        return
    }
    var made: ?CodeInstaller = some(inst)
    Swap(mut s.inst, mut made)
    if stale := made {
        stale.Release()
    }
}

// Takes one use of the shared installer at `owner`, making it when this is the first use, and returns the
// installer's address, valid until the matching `LiveSharedRelease`.
LiveSharedAcquire(owner: uint): layout.CompileError!uint {
    if owner == 0 {
        fail layout.CompileError.Internal()
    }
    s := RtRef[LiveSharedCode](owner)
    var g := s.users.Lock()
    defer g.Unlock()
    if *g.Ref() == 0 && s.inst.IsNone() {
        // No runtime uses the installer, so this holder of `users` has the owner to itself.
        var err: ?layout.CompileError = none
        RtWithMut[LiveSharedCode, mut ?layout.CompileError](owner, mut err, LiveSharedInit)
        if e := err {
            fail e
        }
    }
    if i := &s.inst {
        *g.Mut() = *g.Ref() + 1
        return raw.Addr(raw.Of(i))
    }
    fail layout.CompileError.Internal()
}

// Gives back one use; the last one releases the installer. Every runtime has withdrawn its code by then.
LiveSharedRelease(owner: uint) {
    if owner == 0 {
        return
    }
    s := RtRef[LiveSharedCode](owner)
    var g := s.users.Lock()
    defer g.Unlock()
    n := *g.Ref()
    if n == 0 {
        return
    }
    *g.Mut() = n - 1
    if n == 1 {
        RtWithMut[LiveSharedCode, u32](owner, 0, fn(o: mut LiveSharedCode, unused: u32) {
            _ = unused
            var taken: ?CodeInstaller = none
            Swap(mut o.inst, mut taken)
            if i := taken {
                i.Release()
            }
        })
    }
}

/// The installer a runtime installs through: its own, or a use of the process's shared one. Linear, so
/// exactly one `Release` ends the installer or the use.
linear view struct LiveInstHold {
    own: ?CodeInstaller
    shared_inst: uint
    shared_owner: uint
}

// Takes a use of the shared installer at `owner`, or makes an own installer when `owner` is 0.
LiveInstHold.Acquire(owner: uint): layout.CompileError!LiveInstHold {
    if owner != 0 {
        si := try LiveSharedAcquire(owner)
        return LiveInstHold(own: none, shared_inst: si, shared_owner: owner)
    }
    shims := try BuildLiveTierShimTable()
    space := vm.CodeSpace.NewFresh(vm.MaxCodeRegions) else err {
        fail InstSpaceError(err)
    }
    var inst := MakeCodeInstaller(space)
    inst.SetShims(&shims) else err {
        inst.Release()
        fail err
    }
    return LiveInstHold(own: some(inst), shared_inst: 0, shared_owner: 0)
}

// Holds an installer made elsewhere (the Wasm-only fallback).
LiveInstHold.Own(inst: CodeInstaller): LiveInstHold {
    return LiveInstHold(own: some(inst), shared_inst: 0, shared_owner: 0)
}

// The installer this hold installs through.
LiveInstHold.Inst(&self): &CodeInstaller from self {
    return InstOf(&self.own, self.shared_inst)
}

// True for a use of the shared installer.
LiveInstHold.Shared(&self): bool {
    return self.shared_owner != 0
}

// Releases the own installer or gives back the shared use.
LiveInstHold.Release(self) {
    LiveInstHold(own, shared_inst: _, shared_owner) := self
    if i := own {
        i.Release()
    }
    LiveSharedRelease(shared_owner)
}

/// The installer a runtime's code space installs through: its own, or the shared one it holds a use of.
InstOf(own: &?CodeInstaller, shared: uint): &CodeInstaller from own {
    if i := &*own {
        return i
    }
    return RtRef[CodeInstaller](shared)
}

// True when `addr` lies in one of this context's chunks.
ClusterCode.OwnsCodeAddr(&self, addr: u64): bool {
    for ci in 0..self.st.chunks.n {
        if ch := self.st.chunks.slots.Items()[ci].chunk {
            base := ch.Base()
            if addr >= base && addr - base < Cast[u64](vm.CodeChunkBytes) {
                return true
            }
        }
    }
    return false
}

// Drops every range that starts in one of `cc`'s chunks, keeping the rest in order; returns how many it dropped.
InstRanges.DropClusterCode(mut self, cc: &ClusterCode): int {
    s := self.Slots(self.n)
    var i := 0
    for r in s {
        if !cc.OwnsCodeAddr(r.start) {
            s[i] = r
            i += 1
        }
    }
    dropped := self.n - i
    self.n = i
    return dropped
}

/// A closing runtime of a shared installer withdraws its code: its ranges leave the published code map, then its
/// chunks go back to the space (a chunk still leased or holding unwind rows stays until the space is released).
/// Its unwind rows stay registered: `UnregisterUnwind` drops a whole region's rows, siblings' too, so
/// a row-holding chunk keeps its committed code and rows until the last user's `CodeSpace.Release` unregisters them.
CodeInstaller.WithdrawClusterCode(&self, cc: &ClusterCode) {
    {
        var m := self.map.Lock()
        defer m.Unlock()
        t := m.Mut()
        if t.DropClusterCode(cc) > 0 {
            _ = self.PublishSnapshot(t.All()) else {}
        }
    }
    var g := self.space.Lock()
    for ci in 0..cc.st.chunks.n {
        if ch := cc.st.chunks.slots.Items()[ci].chunk {
            _ = g.FreeChunk(ch) else { false }
        }
    }
    g.Unlock()
}

/// One runtime's own code chunks in one region of the code space it installs through, and how many of them hold
/// registered OS unwind metadata (the [B-1] sibling-close probe).
export struct LiveUnwindChunks {
    export chunks: int
    export with_unwind: int
}

// What `LiveUnwindChunksOf` counts in one read of the tier state.
struct LiveUnwindQuery {
    region: int
    unwind: bool
}

// Counts this runtime's own chunks in region `region` and those of them holding registered OS unwind metadata.
LiveTierState.UnwindChunksIn(&self, region: int): LiveUnwindChunks {
    var out := LiveUnwindChunks(chunks: 0, with_unwind: 0)
    items := self.spaces.Items()
    for i in 0..items.Len() {
        if sp := &items[i] {
            var g := sp.Inst().space.Lock()
            for ci in 0..sp.cc.st.chunks.n {
                if ch := sp.cc.st.chunks.slots.Items()[ci].chunk {
                    if ch.RegionIndex() == region {
                        out.chunks += 1
                        if g.ChunkHasUnwind(ch) {
                            out.with_unwind += 1
                        }
                    }
                }
            }
            g.Unlock()
        }
    }
    return out
}

// One count of `LiveUnwindChunksOf` through `env.tier`, or `none` when no tier runtime is attached.
LiveUnwindCountOf(env: &runtime.Env, region: int, unwind: bool): ?int {
    q := LiveUnwindQuery(region: region, unwind: unwind)
    out := WithLiveTierRuntimeEnvRead[LiveUnwindQuery](env, &q,
        fn(st: mut LiveTierState, arg: &LiveUnwindQuery): LiveHookOut {
            n := st.UnwindChunksIn(arg.region)
            return LiveHookOut.IntVal(v: if arg.unwind { n.with_unwind } else { n.chunks })
    }) else { return none }
    return match out {
        .IntVal(v) { some(v) }
        _ { none }
    }
}

/// This agent's own code chunks in region `region` of the code space it installs through, and how many of them hold
/// registered OS unwind metadata, or `none` when no tier runtime is attached ([B-1] probe: a sibling
/// agent's close must leave these rows registered).
export LiveUnwindChunksOf(env: &runtime.Env, region: int): ?LiveUnwindChunks {
    chunks := LiveUnwindCountOf(env, region, false) else { return none }
    with_unwind := LiveUnwindCountOf(env, region, true) else { return none }
    return some(LiveUnwindChunks(chunks: chunks, with_unwind: with_unwind))
}
