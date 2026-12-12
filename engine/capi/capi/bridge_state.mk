// Why: Holds the shared C ABI status constants, lock-free atomics, spinlock queues, command-channel helpers, and callback stack-bound guards for `oct_capi`.
// What: Status/command/ticket constants, `EngineConfig`/`ClusterConfig`/`AgentConfig`/`InsideCtx`/`InsideCallArg`, `LastAgentCollectionCount`, `LastAgentHeapLost`, `BridgeSetCrashHook`, `InvokeCrashHook`, `WatchAcquire`/`WatchRelease`, `RequestCallerThreadForward`, `RunWithCallbackBounds`, `RunForeignInspectorWithBounds`, and `DrainPostedTasks`.
// How: Coordinates the host thread, dedicated engine thread, foreign-thread posts/interrupts, and caller-thread forwarding via atomic state transitions and condition-style wakeups while keeping `mut InsideCtx` alive above synchronous C callbacks.

import octavian
import std.atomic
import std.mem
import std.runtime

const StOk: i32 = OctOk
const StThrown: i32 = OctThrown
const StTerminated: i32 = OctTerminated
const StClosed: i32 = OctClosed
const StOutOfMemory: i32 = OctOutOfMemory
const StInvalidArgument: i32 = OctInvalidArgument
const StWrongAgent: i32 = OctWrongAgent
const StBusy: i32 = OctBusy
const StNotInside: i32 = OctNotInside
const StUnsupported: i32 = OctUnsupported
const StVersion: i32 = OctVersion
const StWouldBlock: i32 = OctWouldBlock
const StTimeout: i32 = OctTimeout

const NoTimeoutNs: u64 = 0xFFFF_FFFF_FFFF_FFFF
// Exact 64-bit layouts. tools/capi checks these sizes and offsets against the C compiler.
const EngineOptionsSize: u32 = 32
const ClusterOptionsSize: u32 = 32
const AgentOptionsSize: u32 = 56
const RealmOptionsSize: u32 = 16
const ExitInfoSize: u32 = 16
const AgentStatsSize: u32 = 40
const ClassDescSize: u32 = 64
const FunctionDescSize: u32 = 32

const MaxAgentTokens: int = 4096
const TokenPoolCount: int = 256
const MaxHandleTokens: int = 1024
const MaxPostQueue: int = 64
const MaxCapiBytes: uint = 0x7FFF_FFFF
const MaxCapiArgs: uint = 0x0FFF_FFFF
const MaxInspBufBytes: int = 16384
const MaxClusterClasses: int = 128

const WatchClosedBit: u64 = 0x8000_0000_0000_0000
const WatchCountMask: u64 = 0x7FFF_FFFF_FFFF_FFFF

const CmdNone: i32 = 0
const CmdNewCluster: i32 = 1
const CmdFreeCluster: i32 = 2
const CmdNewAgent: i32 = 3
const CmdExitAgent: i32 = 4
const CmdFreeGlobal: i32 = 5
const CmdShutdownEngine: i32 = 6
const CmdInspectorDispatch: i32 = 7
const CmdRegisterClass: i32 = 8
const CmdModuleLoadFinish: i32 = 9

const TicketFree: u32 = 0
const TicketRunning: u32 = 1
const TicketDone: u32 = 2
const TicketDetached: u32 = 3
const TicketDetachPending: u32 = 4
const TicketForwarding: u32 = 5
const TicketForwardInFlight: u32 = 6

const ReqKindDone: u32 = 0
const ReqKindForward: u32 = 1
const ReqKindForwardHost: u32 = 2

struct EngineConfig {
    valid: bool
    opts: octavian.Options
    checks_enabled: bool
}

struct ClusterConfig {
    preset: u32
    lockdown: bool
    shared_memory: bool
    image_region_size: u64
    trusted_space_size: u64
}

struct AgentConfig {
    hard_rel_ns: u64
    soft_rel_ns: u64
    has_seed: bool
    seed: u64
    snapshot_addr: u64
    snapshot_len: u64
}

mut view struct InsideCtx {
    w: mut octavian.Inside
    area: mut HandleArea
    tables: mut AgentTables
    agent_idx: int
    agent_gen: u64
    terminated: bool
}

struct InsideCallArg {
    u64_arg: u64
    u64_arg2: u64
    u64_arg3: u64
    ptr_arg: *u8
    len_arg: uint
    ptr2: *u8
    len2: uint
    ptr3: *u8
}

// Process-wide crash hook atomics.
var GCrashHookFn: atomic.Atomic[u64] = atomic.Atomic[u64].New(0)
var GCrashHookCtx: atomic.Atomic[u64] = atomic.Atomic[u64].New(0)

// Lock-free coordinator atomics (serialized on command side by `GApiBusy` CAS gate).
var GApiBusy: atomic.Atomic[u32] = atomic.Atomic[u32].New(0)
var GApiWake: runtime.Waker = runtime.Waker.New()
var GEngineAlive: atomic.Atomic[u32] = atomic.Atomic[u32].New(0)
var GEngineStopped: atomic.Atomic[u32] = atomic.Atomic[u32].New(1)

var GHasThreadHandle: atomic.Atomic[u32] = atomic.Atomic[u32].New(0)
var GThreadOk: atomic.Atomic[u32] = atomic.Atomic[u32].New(0)
var GThreadHandle: atomic.Atomic[u64] = atomic.Atomic[u64].New(0)
var GThreadErr: atomic.Atomic[u64] = atomic.Atomic[u64].New(0)

var GStartSimulated: atomic.Atomic[u32] = atomic.Atomic[u32].New(0)
var GStartChecksSlot: atomic.Atomic[u64] = atomic.Atomic[u64].New(0)
var GStartStress: atomic.Atomic[u32] = atomic.Atomic[u32].New(0)
var GStartNurseryBlocks: atomic.Atomic[u32] = atomic.Atomic[u32].New(0)
var GStartChecksEnabled: atomic.Atomic[u32] = atomic.Atomic[u32].New(0)

var GEngineCursor: atomic.Atomic[i32] = atomic.Atomic[i32].New(0)
var GClusterCursor: atomic.Atomic[i32] = atomic.Atomic[i32].New(0)
var GAgentCursor: atomic.Atomic[i32] = atomic.Atomic[i32].New(0)
var GNextAgentGen: atomic.Atomic[u64] = atomic.Atomic[u64].New(1)
var GAgentUsed: [MaxAgentTokens]atomic.Atomic[u32] = mem.Zeroed[[MaxAgentTokens]atomic.Atomic[u32]]()
var GAgentReleased: [MaxAgentTokens]atomic.Atomic[u32] = mem.Zeroed[[MaxAgentTokens]atomic.Atomic[u32]]()
var GAgentGen: [MaxAgentTokens]atomic.Atomic[u64] = mem.Zeroed[[MaxAgentTokens]atomic.Atomic[u64]]()
var GAgentExitReason: [MaxAgentTokens]atomic.Atomic[u32] = mem.Zeroed[[MaxAgentTokens]atomic.Atomic[u32]]()
var GAgentExitCollections: [MaxAgentTokens]atomic.Atomic[u64] = mem.Zeroed[[MaxAgentTokens]atomic.Atomic[u64]]()

var GCmdKind: atomic.Atomic[i32] = atomic.Atomic[i32].New(CmdNone)
var GCmdArgU64: atomic.Atomic[u64] = atomic.Atomic[u64].New(0)
var GCmdArg2U64: atomic.Atomic[u64] = atomic.Atomic[u64].New(0)
var GCmdAgentIdx: atomic.Atomic[i32] = atomic.Atomic[i32].New(-1)
var GCmdAgentGen: atomic.Atomic[u64] = atomic.Atomic[u64].New(0)
var GCmdClusterPreset: atomic.Atomic[u32] = atomic.Atomic[u32].New(0)
var GCmdClusterLockdown: atomic.Atomic[u32] = atomic.Atomic[u32].New(0)
var GCmdClusterSharedMem: atomic.Atomic[u32] = atomic.Atomic[u32].New(0)
var GCmdClusterImageSz: atomic.Atomic[u64] = atomic.Atomic[u64].New(0)
var GCmdClusterTrustedSz: atomic.Atomic[u64] = atomic.Atomic[u64].New(0)
var GCmdAgentHardNs: atomic.Atomic[u64] = atomic.Atomic[u64].New(0)
var GCmdAgentSoftNs: atomic.Atomic[u64] = atomic.Atomic[u64].New(0)
var GCmdAgentHasSeed: atomic.Atomic[u32] = atomic.Atomic[u32].New(0)
var GCmdAgentSeed: atomic.Atomic[u64] = atomic.Atomic[u64].New(0)
var GCmdAgentSnapshot: atomic.Atomic[u64] = atomic.Atomic[u64].New(0)
var GCmdAgentSnapshotLen: atomic.Atomic[u64] = atomic.Atomic[u64].New(0)
var GCmdStatus: atomic.Atomic[i32] = atomic.Atomic[i32].New(StOk)
var GCmdOutClassId: atomic.Atomic[u32] = atomic.Atomic[u32].New(0)

struct ClusterClassItem {
    parent_id: u32
    slots: u32
    ext_bytes: u32
    flags: u32
    trace_fn: u64
    fin_fn: u64
    fin_ctx: u64
    name_len: u32
    name: [64]u8
}

// Staging buffer serialized under `GApiBusy` for foreign inspector dispatch (lock-free atomic words).
var GInspBufLen: atomic.Atomic[u32] = atomic.Atomic[u32].New(0)
var GInspBufWords: [MaxInspBufBytes / 8]atomic.Atomic[u64] = mem.Zeroed[[MaxInspBufBytes / 8]atomic.Atomic[u64]]()

// Cluster-level C class registrations (survive across agents in the cluster; serialized by GClClassLock CAS).
var GClClassLock: atomic.Atomic[u32] = atomic.Atomic[u32].New(0)
var GClClassCount: atomic.Atomic[u32] = atomic.Atomic[u32].New(0)
var GClClassParent: [MaxClusterClasses]atomic.Atomic[u32] = mem.Zeroed[[MaxClusterClasses]atomic.Atomic[u32]]()
var GClClassSlots: [MaxClusterClasses]atomic.Atomic[u32] = mem.Zeroed[[MaxClusterClasses]atomic.Atomic[u32]]()
var GClClassExtBytes: [MaxClusterClasses]atomic.Atomic[u32] = mem.Zeroed[[MaxClusterClasses]atomic.Atomic[u32]]()
var GClClassFlags: [MaxClusterClasses]atomic.Atomic[u32] = mem.Zeroed[[MaxClusterClasses]atomic.Atomic[u32]]()
var GClClassTraceFn: [MaxClusterClasses]atomic.Atomic[u64] = mem.Zeroed[[MaxClusterClasses]atomic.Atomic[u64]]()
var GClClassFinFn: [MaxClusterClasses]atomic.Atomic[u64] = mem.Zeroed[[MaxClusterClasses]atomic.Atomic[u64]]()
var GClClassFinCtx: [MaxClusterClasses]atomic.Atomic[u64] = mem.Zeroed[[MaxClusterClasses]atomic.Atomic[u64]]()
var GClClassNameLen: [MaxClusterClasses]atomic.Atomic[u32] = mem.Zeroed[[MaxClusterClasses]atomic.Atomic[u32]]()
var GClClassNameWords: [MaxClusterClasses * 8]atomic.Atomic[u64] = mem.Zeroed[[MaxClusterClasses * 8]atomic.Atomic[u64]]()

// Static opaque token identity pools (addresses never dereferenced by host pointers).
var GEngineTokenWords: [TokenPoolCount]u64 = [0; TokenPoolCount]
var GClusterTokenWords: [TokenPoolCount]u64 = [0; TokenPoolCount]
var GAgentTokenWords: [MaxAgentTokens]u64 = [0; MaxAgentTokens]
var GRealmTokenWords: [MaxHandleTokens]u64 = [0; MaxHandleTokens]
var GScriptTokenWords: [MaxHandleTokens]u64 = [0; MaxHandleTokens]
var GModuleTokenWords: [MaxHandleTokens]u64 = [0; MaxHandleTokens]
var GSessionTokenWords: [TokenPoolCount]u64 = [0; TokenPoolCount]
var GVisitorTokenWord: u64 = 0

var GActiveEngineTokenAddr: atomic.Atomic[u64] = atomic.Atomic[u64].New(0)
var GActiveClusterTokenAddr: atomic.Atomic[u64] = atomic.Atomic[u64].New(0)

// Synchronization wakers and lock-free hot flags.
var GStartDone: atomic.Atomic[u32] = atomic.Atomic[u32].New(0)
var GStartStatus: atomic.Atomic[i32] = atomic.Atomic[i32].New(StOk)
var GStartWake: runtime.Waker = runtime.Waker.New()
var GEngineExitWake: runtime.Waker = runtime.Waker.New()
var GCmdDoneFlag: atomic.Atomic[u32] = atomic.Atomic[u32].New(0)
var GCmdDoneWake: runtime.Waker = runtime.Waker.New()
var GAgentWake: runtime.Waker = runtime.Waker.New()
var GEngineWake: runtime.Waker = runtime.Waker.New()

// Active entered agent and run ticket atomics (lock-free agent / deadline / run loop / caller-thread forwarding).
var GActiveAgentSlotGen: atomic.Atomic[u64] = atomic.Atomic[u64].New(1)
var GActiveWatchPtr: atomic.Atomic[u64] = atomic.Atomic[u64].New(0)
var GActiveWatchSlotGen: atomic.Atomic[u64] = atomic.Atomic[u64].New(0)
var GWatchUsers: atomic.Atomic[u64] = atomic.Atomic[u64].New(0)
var GWatchZeroWake: runtime.Waker = runtime.Waker.New()
var GActiveEnteredAgentIdx: atomic.Atomic[i32] = atomic.Atomic[i32].New(-1)
var GActiveEnteredAgentGen: atomic.Atomic[u64] = atomic.Atomic[u64].New(0)
var GActiveAgentTerminated: atomic.Atomic[u32] = atomic.Atomic[u32].New(0)
var GActiveAgentRunBusy: atomic.Atomic[u32] = atomic.Atomic[u32].New(0)
var GLastAgentCollections: atomic.Atomic[u32] = atomic.Atomic[u32].New(0)
var GLastAgentHeapLost: atomic.Atomic[u32] = atomic.Atomic[u32].New(0)

// Foreign-safe `oct_agent_post` & `oct_agent_request_interrupt` ring buffer (serialized by GPostLock CAS).
var GPostLock: atomic.Atomic[u32] = atomic.Atomic[u32].New(0)
var GPostHead: atomic.Atomic[u32] = atomic.Atomic[u32].New(0)
var GPostTail: atomic.Atomic[u32] = atomic.Atomic[u32].New(0)
var GPostCount: atomic.Atomic[u32] = atomic.Atomic[u32].New(0)
var GPostFns: [MaxPostQueue]atomic.Atomic[u64] = mem.Zeroed[[MaxPostQueue]atomic.Atomic[u64]]()
var GPostCtxs: [MaxPostQueue]atomic.Atomic[u64] = mem.Zeroed[[MaxPostQueue]atomic.Atomic[u64]]()
var GPostAgentIdx: [MaxPostQueue]atomic.Atomic[i32] = mem.Zeroed[[MaxPostQueue]atomic.Atomic[i32]]()
var GPostAgentGen: [MaxPostQueue]atomic.Atomic[u64] = mem.Zeroed[[MaxPostQueue]atomic.Atomic[u64]]()
var GIntFn: atomic.Atomic[u64] = atomic.Atomic[u64].New(0)
var GIntCtx: atomic.Atomic[u64] = atomic.Atomic[u64].New(0)
var GIntAgentIdx: atomic.Atomic[i32] = atomic.Atomic[i32].New(-1)
var GIntAgentGen: atomic.Atomic[u64] = atomic.Atomic[u64].New(0)
var GIntPending: atomic.Atomic[u32] = atomic.Atomic[u32].New(0)

// Active GC-trace guard atomics (`oct_visit` allowed only while `GInGcTrace == 1`).
var GInGcTrace: atomic.Atomic[u32] = atomic.Atomic[u32].New(0)
var GTraceStackLo: atomic.Atomic[u64] = atomic.Atomic[u64].New(0)
var GTraceStackHi: atomic.Atomic[u64] = atomic.Atomic[u64].New(0)
var GTraceExtLo: atomic.Atomic[u64] = atomic.Atomic[u64].New(0)
var GTraceExtHi: atomic.Atomic[u64] = atomic.Atomic[u64].New(0)
var GTraceVisited: atomic.Atomic[u64] = atomic.Atomic[u64].New(0)
var GTraceInsideAddr: atomic.Atomic[u64] = atomic.Atomic[u64].New(0)
var GTraceInstIdx: atomic.Atomic[i32] = atomic.Atomic[i32].New(-1)
var GTraceBagSlot: atomic.Atomic[u32] = atomic.Atomic[u32].New(0)

// Run ticket + caller-thread forwarding state.
var GTicketLock: atomic.Atomic[u32] = atomic.Atomic[u32].New(0)
var GTicketAgentExited: atomic.Atomic[u32] = atomic.Atomic[u32].New(1)
var GTicketState: atomic.Atomic[u32] = atomic.Atomic[u32].New(TicketFree)
var GTicketNextGen: atomic.Atomic[u64] = atomic.Atomic[u64].New(1)
var GTicketCurGen: atomic.Atomic[u64] = atomic.Atomic[u64].New(0)
var GTicketFnAddr: atomic.Atomic[u64] = atomic.Atomic[u64].New(0)
var GTicketCtxAddr: atomic.Atomic[u64] = atomic.Atomic[u64].New(0)
var GTicketDetachAddr: atomic.Atomic[u64] = atomic.Atomic[u64].New(0)
var GTicketResult: atomic.Atomic[i32] = atomic.Atomic[i32].New(StOk)
var GTicketPendingRun: atomic.Atomic[u32] = atomic.Atomic[u32].New(0)
var GTicketWake: runtime.Waker = runtime.Waker.New()
var GTicketFwdKind: atomic.Atomic[u32] = atomic.Atomic[u32].New(0)
var GTicketFwdFn: atomic.Atomic[u64] = atomic.Atomic[u64].New(0)
var GTicketFwdArgs: atomic.Atomic[u64] = atomic.Atomic[u64].New(0)
var GTicketFwdDepth: atomic.Atomic[u32] = atomic.Atomic[u32].New(0)
var GTicketFwdReplyReady: atomic.Atomic[u32] = atomic.Atomic[u32].New(0)
var GTicketFwdReplyStatus: atomic.Atomic[i32] = atomic.Atomic[i32].New(StOk)
var GTicketFwdReplyWake: runtime.Waker = runtime.Waker.New()

// Active inside-stack verification state.
var GInCallback: atomic.Atomic[u32] = atomic.Atomic[u32].New(0)
var GCallbackStackLo: atomic.Atomic[u64] = atomic.Atomic[u64].New(0)
var GCallbackStackHi: atomic.Atomic[u64] = atomic.Atomic[u64].New(0)
var GCallbackAgentIdx: atomic.Atomic[i32] = atomic.Atomic[i32].New(-1)
var GCallbackAgentGen: atomic.Atomic[u64] = atomic.Atomic[u64].New(0)
var GCallbackInsideAddr: atomic.Atomic[u64] = atomic.Atomic[u64].New(0)
var GAgentThreadLo: atomic.Atomic[u64] = atomic.Atomic[u64].New(0)
var GAgentThreadHi: atomic.Atomic[u64] = atomic.Atomic[u64].New(0)

/// Returns the nursery collection count recorded by the most recent entered agent.
export LastAgentCollectionCount(): u32 {
    return AcqU32(&GLastAgentCollections)
}

/// Returns true when the most recent entered agent reported heap integrity loss.
export LastAgentHeapLost(): bool {
    return AcqU32(&GLastAgentHeapLost) != 0
}

/// Registers or clears the process-wide C crash hook invoked from `MkPanicHook`.
BridgeSetCrashHook(fn_ptr: *u8, ctx: *u8): i32 {
    RelU64(&GCrashHookCtx, PtrAddr(ctx))
    RelU64(&GCrashHookFn, PtrAddr(fn_ptr))
    return StOk
}

/// Invokes any registered C crash hook before `MkPanicHook` returns.
InvokeCrashHook(info: &runtime.PanicInfo) {
    fn_addr := AcqU64(&GCrashHookFn)
    if fn_addr == 0 {
        return
    }
    ctx_addr := AcqU64(&GCrashHookCtx)
    fb := info.file.AsBytes()
    mb := info.message.AsBytes()
    CallCrashFn(
        fn_addr,
        VoidFromAddr(ctx_addr),
        info.code,
        SliceDataPtr(fb),
        Cast[uint](fb.Len()),
        Trunc[u32](info.line),
        Trunc[u32](info.column),
        SliceDataPtr(mb),
        Cast[uint](mb.Len()),
    )
}

AcqU32(a: &atomic.Atomic[u32]): u32 {
    // acquire; pairs with release stores in RelU32 / CasU32 / SwapU32.
    return a.Load(atomic.Acquire)
}

RelU32(a: &atomic.Atomic[u32], v: u32) {
    // release; pairs with acquire loads in AcqU32 / CasU32 / SwapU32.
    a.Store(v, atomic.Release)
}

AcqI32(a: &atomic.Atomic[i32]): i32 {
    // acquire; pairs with release stores in RelI32.
    return a.Load(atomic.Acquire)
}

RelI32(a: &atomic.Atomic[i32], v: i32) {
    // release; pairs with acquire loads in AcqI32.
    a.Store(v, atomic.Release)
}

AcqU64(a: &atomic.Atomic[u64]): u64 {
    // acquire; pairs with release stores in RelU64 / CasU64 / AddU64 / SubU64.
    return a.Load(atomic.Acquire)
}

RelU64(a: &atomic.Atomic[u64], v: u64) {
    // release; pairs with acquire loads in AcqU64 / CasU64 / AddU64 / SubU64.
    a.Store(v, atomic.Release)
}

CasU32(a: &atomic.Atomic[u32], old_v: u32, new_v: u32): bool {
    // acq_rel; pairs with release stores in RelU32 and acquire loads in AcqU32.
    return a.CompareExchange(old_v, new_v, atomic.AcqRel, atomic.Acquire).ok
}

CasU64(a: &atomic.Atomic[u64], old_v: u64, new_v: u64): bool {
    // acq_rel; pairs with release stores in RelU64 and acquire loads in AcqU64.
    return a.CompareExchange(old_v, new_v, atomic.AcqRel, atomic.Acquire).ok
}

SwapU32(a: &atomic.Atomic[u32], v: u32): u32 {
    // acq_rel; pairs with release stores in RelU32 and acquire loads in AcqU32.
    return a.Swap(v, atomic.AcqRel)
}

AddU64(a: &atomic.Atomic[u64], d: u64): u64 {
    // acq_rel; pairs with acquire/release updates on the shared counter.
    return a.FetchAdd(d, atomic.AcqRel)
}

SubU64(a: &atomic.Atomic[u64], d: u64): u64 {
    // acq_rel; pairs with acquire/release updates on the shared counter.
    return a.FetchSub(d, atomic.AcqRel)
}

AcquireApiGate(io: Io): bool {
    for {
        if CasU32(&GApiBusy, 0, 1) {
            return true
        }
        GApiWake.Wait(io) else { return false }
    }
}

ReleaseApiGate() {
    RelU32(&GApiBusy, 0)
    GApiWake.Wake()
}

AcquirePostLock() {
    for {
        if CasU32(&GPostLock, 0, 1) { return }
    }
}

ReleasePostLock() {
    RelU32(&GPostLock, 0)
}

AcquireClClassLock() {
    for {
        if CasU32(&GClClassLock, 0, 1) { return }
    }
}

ReleaseClClassLock() {
    RelU32(&GClClassLock, 0)
}

ResetPostQueue() {
    AcquirePostLock()
    defer ReleasePostLock()
    RelU32(&GPostHead, 0)
    RelU32(&GPostTail, 0)
    RelU32(&GPostCount, 0)
}

ResetClusterClasses() {
    AcquireClClassLock()
    defer ReleaseClClassLock()
    RelU32(&GClClassCount, 0)
}

PackNameWords(nb: []u8, base_word: int) {
    for w in 0..8 {
        var acc: u64 = 0
        for b in 0..8 {
            idx := (w * 8) + b
            if idx < nb.Len() {
                acc = acc | (u64(nb[idx]) << Cast[u32](b * 8))
            }
        }
        RelU64(&GClClassNameWords[base_word + w], acc)
    }
}

UnpackNameWords(base_word: int, out_name: mut [64]u8) {
    for w in 0..8 {
        acc := AcqU64(&GClClassNameWords[base_word + w])
        for b in 0..8 {
            out_name[(w * 8) + b] = Trunc[u8]((acc >> Cast[u32](b * 8)) & 0xFF)
        }
    }
}

GetClusterClassItem(cidx: int): ?ClusterClassItem {
    AcquireClClassLock()
    defer ReleaseClClassLock()
    if cidx < 0 || cidx >= Cast[int](AcqU32(&GClClassCount)) { return none }
    var nm: [64]u8 = [0; 64]
    UnpackNameWords(cidx * 8, mut nm)
    return some(ClusterClassItem(
        parent_id: AcqU32(&GClClassParent[cidx]),
        slots: AcqU32(&GClClassSlots[cidx]),
        ext_bytes: AcqU32(&GClClassExtBytes[cidx]),
        flags: AcqU32(&GClClassFlags[cidx]),
        trace_fn: AcqU64(&GClClassTraceFn[cidx]),
        fin_fn: AcqU64(&GClClassFinFn[cidx]),
        fin_ctx: AcqU64(&GClClassFinCtx[cidx]),
        name_len: AcqU32(&GClClassNameLen[cidx]),
        name: nm,
    ))
}

ClusterClassCountNow(): int {
    return Cast[int](AcqU32(&GClClassCount))
}

AcquireTicketLock() {
    for {
        if CasU32(&GTicketLock, 0, 1) { return }
    }
}

ReleaseTicketLock() {
    RelU32(&GTicketLock, 0)
}

SaveThreadHandle(th: octavian.EngineThreadHandle) {
    RelU32(&GThreadOk, if th.ok { 1 } else { 0 })
    RelU64(&GThreadHandle, th.handle)
    RelU64(&GThreadErr, Trunc[u64](th.os_err))
    RelU32(&GHasThreadHandle, 1)
}

TakeThreadHandle(): ?octavian.EngineThreadHandle {
    if AcqU32(&GHasThreadHandle) == 0 {
        return none
    }
    RelU32(&GHasThreadHandle, 0)
    return some(octavian.EngineThreadHandle(
        ok: AcqU32(&GThreadOk) != 0,
        handle: AcqU64(&GThreadHandle),
        os_err: Trunc[i64](AcqU64(&GThreadErr)),
    ))
}

OnActiveCallbackStack(): bool {
    if AcqU32(&GInCallback) == 0 {
        return false
    }
    b := runtime.StackBounds()
    if b.hi == 0 {
        return false
    }
    return u64(b.lo) == AcqU64(&GCallbackStackLo) && u64(b.hi) == AcqU64(&GCallbackStackHi)
}

OnActiveTraceStack(): bool {
    if AcqU32(&GInGcTrace) == 0 {
        return false
    }
    b := runtime.StackBounds()
    if b.hi == 0 {
        return false
    }
    return u64(b.lo) == AcqU64(&GTraceStackLo) && u64(b.hi) == AcqU64(&GTraceStackHi)
}

OnActiveAgentThread(): bool {
    hi := AcqU64(&GAgentThreadHi)
    if hi == 0 {
        return false
    }
    b := runtime.StackBounds()
    return b.hi != 0 && u64(b.lo) == AcqU64(&GAgentThreadLo) && u64(b.hi) == hi
}

PushCallbackInsideAddr(ctx: mut InsideCtx): u64 {
    prev := AcqU64(&GCallbackInsideAddr)
    RelU64(&GCallbackInsideAddr, AddrOfMut(ctx))
    return prev
}

PopLastClusterClassSlot() {
    AcquireClClassLock()
    defer ReleaseClClassLock()
    cur := AcqU32(&GClClassCount)
    if cur > 0 {
        RelU32(&GClClassCount, cur -% 1)
    }
}

MatchTokenByBase(ptr: *u8, base_addr: u64, count: int): int {
    if !ValidAlignedPtr(ptr, 8) {
        return -1
    }
    addr := PtrAddr(ptr)
    if addr < base_addr {
        return -1
    }
    diff := addr - base_addr
    if (diff & 7) != 0 {
        return -1
    }
    idx := diff >> 3
    if idx >= Cast[u64](count) {
        return -1
    }
    return Cast[int](idx)
}

FindEngineIdx(p: *u8): int { return MatchTokenByBase(p, AddrOf(&GEngineTokenWords[0]), TokenPoolCount) }
FindClusterIdx(p: *u8): int { return MatchTokenByBase(p, AddrOf(&GClusterTokenWords[0]), TokenPoolCount) }
FindAgentIdx(p: *u8): int { return MatchTokenByBase(p, AddrOf(&GAgentTokenWords[0]), MaxAgentTokens) }
FindRealmIdx(p: *u8): int { return MatchTokenByBase(p, AddrOf(&GRealmTokenWords[0]), MaxHandleTokens) }
FindScriptIdx(p: *u8): int { return MatchTokenByBase(p, AddrOf(&GScriptTokenWords[0]), MaxHandleTokens) }
FindModuleIdx(p: *u8): int { return MatchTokenByBase(p, AddrOf(&GModuleTokenWords[0]), MaxHandleTokens) }
FindSessionIdx(p: *u8): int { return MatchTokenByBase(p, AddrOf(&GSessionTokenWords[0]), TokenPoolCount) }

ComputeAbsDeadline(rel_ns: u64): u64 {
    if rel_ns == 0 || rel_ns == NoTimeoutNs {
        return 0
    }
    now := octavian.MonotonicNowNs()
    abs := now +% rel_ns
    return if abs <= now { NoTimeoutNs -% 1 } else { abs }
}

WatchAcquire(): (addr: u64, slot_gen: u64) {
    for {
        st := AcqU64(&GWatchUsers)
        if (st & WatchClosedBit) != 0 {
            return (addr: 0, slot_gen: 0)
        }
        if CasU64(&GWatchUsers, st, st +% 1) {
            addr := AcqU64(&GActiveWatchPtr)
            slot_gen := AcqU64(&GActiveWatchSlotGen)
            if addr == 0 || slot_gen == 0 {
                WatchRelease()
                return (addr: 0, slot_gen: 0)
            }
            return (addr: addr, slot_gen: slot_gen)
        }
    }
}

WatchRelease() {
    prev := SubU64(&GWatchUsers, 1)
    if (prev & WatchCountMask) == 1 && (prev & WatchClosedBit) != 0 {
        GWatchZeroWake.Wake()
    }
}

DrainActiveWatchOnShutdown(io: Io) {
    RelU64(&GActiveWatchPtr, 0)
    RelU64(&GActiveWatchSlotGen, 0)
    // acq_rel; pairs with acquire/release updates in WatchAcquire and WatchRelease.
    _ = GWatchUsers.FetchOr(WatchClosedBit, atomic.AcqRel)
    nio := io.NoCancel()
    for {
        if (AcqU64(&GWatchUsers) & WatchCountMask) == 0 {
            break
        }
        GWatchZeroWake.Wait(nio) else {}
    }
}

SetActiveWatchDeadlines(expected_idx: int, expected_agen: u64, hard_rel_ns: u64, soft_rel_ns: u64): bool {
    got := WatchAcquire()
    if got.addr == 0 { return false }
    defer WatchRelease()
    if AcqI32(&GActiveEnteredAgentIdx) != Trunc[i32](expected_idx) { return false }
    if AcqU64(&GActiveEnteredAgentGen) != expected_agen { return false }
    cw := RefFromAddr[octavian.CapiWatchSlot](Trunc[uint](got.addr))
    return cw.ArmDeadlines(got.slot_gen, ComputeAbsDeadline(hard_rel_ns), ComputeAbsDeadline(soft_rel_ns))
}

PokeActiveAgentTerm(expected_idx: int, expected_agen: u64) {
    got := WatchAcquire()
    if got.addr == 0 { return }
    defer WatchRelease()
    if expected_idx >= 0 {
        if AcqI32(&GActiveEnteredAgentIdx) != Trunc[i32](expected_idx) { return }
        if AcqU64(&GActiveEnteredAgentGen) != expected_agen { return }
    }
    cw := RefFromAddr[octavian.CapiWatchSlot](Trunc[uint](got.addr))
    _ = cw.PokeTerm(got.slot_gen)
}

PokeActiveAgentHost(expected_idx: int, expected_agen: u64): bool {
    got := WatchAcquire()
    if got.addr == 0 { return false }
    defer WatchRelease()
    if AcqI32(&GActiveEnteredAgentIdx) != Trunc[i32](expected_idx) { return false }
    if AcqU64(&GActiveEnteredAgentGen) != expected_agen { return false }
    cw := RefFromAddr[octavian.CapiWatchSlot](Trunc[uint](got.addr))
    return cw.PokeHost(got.slot_gen)
}

CheckAbiVersion(ver: u32): bool {
    return ver == AbiVersion
}

LayoutStatus(size: u32, expected: u32): i32 {
    if size < expected { return StInvalidArgument }
    if size > expected { return StVersion }
    return StOk
}

DefaultClusterCfg(): ClusterConfig {
    return ClusterConfig(preset: 0, lockdown: false, shared_memory: false, image_region_size: 0, trusted_space_size: 0)
}

DefaultAgentCfg(): AgentConfig {
    return AgentConfig(hard_rel_ns: 0, soft_rel_ns: 0, has_seed: false, seed: 0, snapshot_addr: 0, snapshot_len: 0)
}

SendEngineCmdUnderGate(io: Io, kind: i32, arg_u64: u64, agent_idx: int, agent_gen: u64, cl_cfg: ClusterConfig, ag_cfg: AgentConfig, wake_agent: bool): i32 {
    if OnActiveAgentThread() {
        return StBusy
    }
    if AcqU32(&GEngineAlive) == 0 {
        return StClosed
    }
    RelU64(&GCmdArgU64, arg_u64)
    RelI32(&GCmdAgentIdx, Trunc[i32](agent_idx))
    RelU64(&GCmdAgentGen, agent_gen)
    RelU32(&GCmdClusterPreset, cl_cfg.preset)
    RelU32(&GCmdClusterLockdown, if cl_cfg.lockdown { 1 } else { 0 })
    RelU32(&GCmdClusterSharedMem, if cl_cfg.shared_memory { 1 } else { 0 })
    RelU64(&GCmdClusterImageSz, cl_cfg.image_region_size)
    RelU64(&GCmdClusterTrustedSz, cl_cfg.trusted_space_size)
    RelU64(&GCmdAgentHardNs, ag_cfg.hard_rel_ns)
    RelU64(&GCmdAgentSoftNs, ag_cfg.soft_rel_ns)
    RelU32(&GCmdAgentHasSeed, if ag_cfg.has_seed { 1 } else { 0 })
    RelU64(&GCmdAgentSeed, ag_cfg.seed)
    RelU64(&GCmdAgentSnapshot, ag_cfg.snapshot_addr)
    RelU64(&GCmdAgentSnapshotLen, ag_cfg.snapshot_len)
    RelI32(&GCmdStatus, StOk)
    RelI32(&GCmdKind, kind)
    RelU32(&GCmdDoneFlag, 0)
    if wake_agent {
        GAgentWake.Wake()
    }
    GEngineWake.Wake()
    for {
        if AcqU32(&GCmdDoneFlag) != 0 {
            break
        }
        // Once posted, the command owns a borrow of the caller's input until the reply.
        GCmdDoneWake.Wait(io.NoCancel()) else {}
    }
    return AcqI32(&GCmdStatus)
}

SendEngineCmdAndWait(io: Io, kind: i32, arg_u64: u64, agent_idx: int, agent_gen: u64, cl_cfg: ClusterConfig, ag_cfg: AgentConfig, wake_agent: bool): i32 {
    if !AcquireApiGate(io) { return StTerminated }
    defer ReleaseApiGate()
    return SendEngineCmdUnderGate(io, kind, arg_u64, agent_idx, agent_gen, cl_cfg, ag_cfg, wake_agent)
}

CompleteEngineCmd(io: Io, st: i32) {
    _ = io
    RelI32(&GCmdStatus, st)
    RelI32(&GCmdKind, CmdNone)
    RelU32(&GCmdDoneFlag, 1)
    GCmdDoneWake.Wake()
}

/// Forwards an `OCT_FN_CALLER_THREAD` callback to the caller waiting in `oct_run_next` and awaits `oct_run_reply`.
RequestCallerThreadForward(req_kind: u32, fn_addr: u64, args_addr: u64, depth: u32): i32 {
    io := runtime.TaskIo() else { return StUnsupported }
    AcquireTicketLock()
    if AcqU32(&GTicketState) != TicketRunning {
        ReleaseTicketLock()
        return StUnsupported
    }
    RelU32(&GTicketFwdKind, req_kind)
    RelU64(&GTicketFwdFn, fn_addr)
    RelU64(&GTicketFwdArgs, args_addr)
    RelU32(&GTicketFwdDepth, depth)
    RelU32(&GTicketFwdReplyReady, 0)
    RelI32(&GTicketFwdReplyStatus, StOk)
    RelU32(&GTicketState, TicketForwarding)
    GTicketWake.Wake()
    ReleaseTicketLock()

    var terminated_early := false
    for {
        if AcqU32(&GTicketFwdReplyReady) != 0 {
            break
        }
        var wait_err := false
        if AcqU32(&GActiveAgentTerminated) == 0 {
            GTicketFwdReplyWake.Wait(io) else { wait_err = true }
            if !wait_err {
                continue
            }
        }
        AcquireTicketLock()
        if AcqU32(&GTicketFwdReplyReady) != 0 {
            ReleaseTicketLock()
            break
        }
        tst := AcqU32(&GTicketState)
        if tst == TicketForwarding {
            RelU32(&GTicketState, TicketRunning)
            ReleaseTicketLock()
            return StTerminated
        }
        ReleaseTicketLock()
        if tst == TicketForwardInFlight {
            // Caller already popped `args_addr` (`fa`/`c_args`/`out_h` on our stack);
            // keep stack frame live until `oct_run_reply` signals completion.
            terminated_early = true
            GTicketFwdReplyWake.Wait(io.NoCancel()) else {}
            continue
        }
        return StTerminated
    }
    return if terminated_early { StTerminated } else { AcqI32(&GTicketFwdReplyStatus) }
}

// Replays cluster-registered C native classes onto a freshly entered agent.
ReplayClusterClassesOnAgent(ctx: mut InsideCtx) {
    n := ClusterClassCountNow()
    for i in 0..n {
        if item := GetClusterClassItem(i) {
            nlen := Cast[int](item.name_len)
            cname := str.From(item.name[0..nlen]) else { "NativeClass" }
            _ = RegisterOneCClassInCtx(
                ctx,
                cname,
                item.parent_id,
                item.slots,
                item.ext_bytes,
                (item.flags & 1) != 0,
                item.trace_fn,
                item.fin_fn,
                item.fin_ctx,
            )
        }
    }
}

// Executes one synchronous callback with stack bounds armed so inside `oct_*` functions succeed.
// Polls weak globals and external-buffer finalizers BEFORE clearing callback bounds so `oct_weak_fn`/`oct_free_fn`
// never self-deadlock on foreign-safe APIs or drop finalizers.
RunWithCallbackBounds(ctx: mut InsideCtx, agent_idx: int, agent_gen: u64, fn_addr: u64, ctx_ptr: *u8, is_post: bool): i32 {
    agent_ptr := RefToOpaquePtr(&GAgentTokenWords[agent_idx])
    b := runtime.StackBounds()
    RelU64(&GCallbackStackLo, u64(b.lo))
    RelU64(&GCallbackStackHi, u64(b.hi))
    RelI32(&GCallbackAgentIdx, Trunc[i32](agent_idx))
    RelU64(&GCallbackAgentGen, agent_gen)
    RelU64(&GCallbackInsideAddr, AddrOfMut(ctx))
    RelU32(&GInCallback, 1)
    var st := StOk
    if is_post {
        CallPostFn(fn_addr, ctx_ptr, agent_ptr)
    } else {
        st = CallRunFn(fn_addr, ctx_ptr, agent_ptr)
    }
    RelU64(&GCallbackInsideAddr, AddrOfMut(ctx))
    ctx.area.ResetUserScopes(mut *ctx.w)
    ctx.area.PollWeakGlobals(mut *ctx.w)
    _ = ctx.w.PollBufferFinalizers()
    RelU32(&GInCallback, 0)
    RelU64(&GCallbackInsideAddr, 0)
    RelI32(&GCallbackAgentIdx, -1)
    RelU64(&GCallbackAgentGen, 0)
    RelU32(&GLastAgentCollections, ctx.w.CollectionCount())
    RelU32(&GLastAgentHeapLost, if ctx.w.HeapLost() { 1 } else { 0 })
    return st
}

// Runs foreign-thread `oct_inspector_dispatch` under armed callback bounds.
RunForeignInspectorWithBounds(ctx: mut InsideCtx, agent_idx: int, agent_gen: u64, sidx_u64: u64): i32 {
    b := runtime.StackBounds()
    RelU64(&GCallbackStackLo, u64(b.lo))
    RelU64(&GCallbackStackHi, u64(b.hi))
    RelI32(&GCallbackAgentIdx, Trunc[i32](agent_idx))
    RelU64(&GCallbackAgentGen, agent_gen)
    RelU64(&GCallbackInsideAddr, AddrOfMut(ctx))
    RelU32(&GInCallback, 1)
    st := HandleForeignInspectorDispatch(ctx, sidx_u64)
    RelU64(&GCallbackInsideAddr, AddrOfMut(ctx))
    ctx.area.ResetUserScopes(mut *ctx.w)
    ctx.area.PollWeakGlobals(mut *ctx.w)
    _ = ctx.w.PollBufferFinalizers()
    RelU32(&GInCallback, 0)
    RelU64(&GCallbackInsideAddr, 0)
    RelI32(&GCallbackAgentIdx, -1)
    RelU64(&GCallbackAgentGen, 0)
    return st
}

PopPostedTask(): (fn_addr: u64, ctx_addr: u64, p_idx: i32, p_gen: u64) {
    AcquirePostLock()
    defer ReleasePostLock()
    cnt := AcqU32(&GPostCount)
    if cnt == 0 {
        return (fn_addr: 0, ctx_addr: 0, p_idx: -1, p_gen: 0)
    }
    head := AcqU32(&GPostHead)
    h := Cast[int](head)
    fn_addr := AcqU64(&GPostFns[h])
    ctx_addr := AcqU64(&GPostCtxs[h])
    p_idx := AcqI32(&GPostAgentIdx[h])
    p_gen := AcqU64(&GPostAgentGen[h])
    RelU32(&GPostHead, (head +% 1) % Cast[u32](MaxPostQueue))
    RelU32(&GPostCount, cnt -% 1)
    return (fn_addr: fn_addr, ctx_addr: ctx_addr, p_idx: p_idx, p_gen: p_gen)
}

PushPostedTask(fn_addr: u64, ctx_addr: u64, aidx: i32, agen: u64): bool {
    AcquirePostLock()
    defer ReleasePostLock()
    cnt := AcqU32(&GPostCount)
    if cnt >= Cast[u32](MaxPostQueue) { return false }
    tail := AcqU32(&GPostTail)
    t := Cast[int](tail)
    RelU64(&GPostFns[t], fn_addr)
    RelU64(&GPostCtxs[t], ctx_addr)
    RelI32(&GPostAgentIdx[t], aidx)
    RelU64(&GPostAgentGen[t], agen)
    RelU32(&GPostTail, (tail +% 1) % Cast[u32](MaxPostQueue))
    RelU32(&GPostCount, cnt +% 1)
    return true
}

AddClusterClassSlot(
    nb: []u8,
    parent_id: u32,
    slot_count: u32,
    ext_bytes: u32,
    flags: u32,
    trace_fn: u64,
    fin_fn: u64,
    fin_ctx: u64,
): int {
    AcquireClClassLock()
    defer ReleaseClClassLock()
    cur := Cast[int](AcqU32(&GClClassCount))
    if cur >= MaxClusterClasses { return -1 }
    PackNameWords(nb, cur * 8)
    RelU32(&GClClassNameLen[cur], Trunc[u32](nb.Len()))
    RelU32(&GClClassParent[cur], parent_id)
    RelU32(&GClClassSlots[cur], slot_count)
    RelU32(&GClClassExtBytes[cur], ext_bytes)
    RelU32(&GClClassFlags[cur], flags)
    RelU64(&GClClassTraceFn[cur], trace_fn)
    RelU64(&GClClassFinFn[cur], fin_fn)
    RelU64(&GClClassFinCtx[cur], fin_ctx)
    RelU32(&GClClassCount, Trunc[u32](cur + 1))
    return cur
}

StoreInspMsg(sl: []u8) {
    words := (sl.Len() + 7) / 8
    for w in 0..words {
        var acc: u64 = 0
        for b in 0..8 {
            idx := (w * 8) + b
            if idx < sl.Len() {
                acc = acc | (u64(sl[idx]) << Cast[u32](b * 8))
            }
        }
        RelU64(&GInspBufWords[w], acc)
    }
    RelU32(&GInspBufLen, Trunc[u32](sl.Len()))
}

LoadInspMsg(dst: mut []u8): int {
    n := Cast[int](AcqU32(&GInspBufLen))
    if n <= 0 || n > dst.Len() { return 0 }
    words := (n + 7) / 8
    for w in 0..words {
        acc := AcqU64(&GInspBufWords[w])
        for b in 0..8 {
            idx := (w * 8) + b
            if idx < n {
                dst[idx] = Trunc[u8]((acc >> Cast[u32](b * 8)) & 0xFF)
            }
        }
    }
    return n
}

PopInterruptForAgent(agent_idx: int, agent_gen: u64): (fn_addr: u64, ctx_addr: u64) {
    AcquirePostLock()
    defer ReleasePostLock()
    if AcqU32(&GIntPending) == 0 {
        return (fn_addr: 0, ctx_addr: 0)
    }
    iaidx := Cast[int](AcqI32(&GIntAgentIdx))
    iagen := AcqU64(&GIntAgentGen)
    RelU32(&GIntPending, 0)
    if iaidx != agent_idx || iagen != agent_gen {
        return (fn_addr: 0, ctx_addr: 0)
    }
    return (fn_addr: AcqU64(&GIntFn), ctx_addr: AcqU64(&GIntCtx))
}

ClearInterruptForAgent(agent_idx: int, agent_gen: u64) {
    AcquirePostLock()
    defer ReleasePostLock()
    if Cast[int](AcqI32(&GIntAgentIdx)) == agent_idx && AcqU64(&GIntAgentGen) == agent_gen {
        RelU32(&GIntPending, 0)
        RelU64(&GIntFn, 0)
        RelU64(&GIntCtx, 0)
        RelI32(&GIntAgentIdx, -1)
        RelU64(&GIntAgentGen, 0)
    }
}

// Drains any foreign-posted tasks (`oct_agent_post`) and pending host interrupt callbacks (`oct_agent_request_interrupt`).
DrainPostedTasks(ctx: mut InsideCtx, agent_idx: int, agent_gen: u64) {
    intr := PopInterruptForAgent(agent_idx, agent_gen)
    if intr.fn_addr != 0 {
        _ = RunWithCallbackBounds(ctx, agent_idx, agent_gen, intr.fn_addr, VoidFromAddr(intr.ctx_addr), false)
    }
    for {
        item := PopPostedTask()
        if item.fn_addr == 0 {
            break
        }
        if Cast[int](item.p_idx) == agent_idx && item.p_gen == agent_gen {
            _ = RunWithCallbackBounds(ctx, agent_idx, agent_gen, item.fn_addr, VoidFromAddr(item.ctx_addr), true)
        }
    }
}
