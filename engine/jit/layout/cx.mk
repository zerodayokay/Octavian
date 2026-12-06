// Why: Exports `Cx` context offsets from `r15` and negative cross-task poke-record displacements for JIT codegen.
// What: `CxSize`, `CxCageBase`..`CxCode`, `CxNativeLimit`, and `CxInterrupt`.
// How: Derives `Cx*` offsets from `oct_heap.cx` (`mem.OffsetOf`), keeping hot JIT fields within the `[-128, 127]` `disp8` window, and computes poke offsets relative to `BlockCxOffset` in `oct_heap.trusted`.

import oct_heap.cx
import oct_heap.trusted

/// Total size in bytes of `oct_heap.cx.Cx` (208).
export const CxSize: int = cx.CxSize

/// Byte offset of Cx.cage_base (0); generated code holds it in r14 and reads the field only to load r14.
export const CxCageBase: int = cx.OffCageBase

/// Byte offset of Cx.realm (8): the realm record's address, read by the dependency test.
export const CxRealm: int = cx.OffRealm

/// Byte offset of Cx.vm_sp (16).
export const CxVmSp: int = cx.OffVmSp

/// Byte offset of Cx.vm_limit (24).
export const CxVmLimit: int = cx.OffVmLimit

/// Byte offset of Cx.js_depth (32), a u32: every JS prologue's increment and epilogue's decrement.
export const CxJsDepth: int = cx.OffJsDepth

/// Byte offset of Cx.js_depth_limit (36), a u32: every JS prologue's compare.
export const CxJsDepthLimit: int = cx.OffJsDepthLimit

/// Byte offset of Cx.vm_base (40): every VM offset made an address, Glint's `rbx` reload after a call.
export const CxVmBase: int = cx.OffVmBase

/// Byte offset of Cx.exit_fp (48).
export const CxExitFp: int = cx.OffExitFp

/// Byte offset of Cx.exit_pc (56).
export const CxExitPc: int = cx.OffExitPc

/// Byte offset of Cx.tier_budget (64): the base of the agent's tier-budget table, read by every budget decrement.
export const CxTierBudget: int = cx.OffTierBudget

/// Byte offset of Cx.satb_cursor (72): read and written by the barrier's inline SATB append.
export const CxSatbCursor: int = cx.OffSatbCursor

/// Byte offset of Cx.alloc_top (80).
export const CxAllocTop: int = cx.OffAllocTop

/// Byte offset of Cx.alloc_limit (88).
export const CxAllocLimit: int = cx.OffAllocLimit

/// Byte offset of Cx.barrier_state (96), a u32: the first test of every barrier fast path.
export const CxBarrierState: int = cx.OffBarrierState

/// Byte offset of Cx.lumen_pc (100): the innermost Ray frame's bytecode offset.
export const CxLumenPc: int = cx.OffLumenPc

/// Byte offset of Cx.code_table (104).
export const CxCodeTable: int = cx.OffCodeTable

/// Byte offset of Cx.shape_table (112).
export const CxShapeTable: int = cx.OffShapeTable

/// Byte offset of Cx.lumen_fp (120).
export const CxLumenFp: int = cx.OffLumenFp

/// Byte offset of Cx.satb_limit (128): one compare after a SATB append, while marking only.
export const CxSatbLimit: int = cx.OffSatbLimit

/// Byte offset of Cx.stack_limit (136): used by the prologue's `limit_slow` only.
export const CxStackLimit: int = cx.OffStackLimit

/// Byte offset of Cx.entry_top (144): used by the entry stub only.
export const CxEntryTop: int = cx.OffEntryTop

/// Byte offset of Cx.pending (152): throw and catch paths.
export const CxPending: int = cx.OffPending

/// Byte offset of Cx.collect_due (160), a u64: the collection-due word a poll may test; cold, since the
/// frame loop tests it in Mk code and generated code's polls return to the frame loop.
export const CxCollectDue: int = cx.OffCollectDue

/// Byte offset of Cx.agent_id (176), a u32: used by exit stubs.
export const CxAgentId: int = cx.OffAgentId

/// Byte offset of Cx.flags (180), a u32.
export const CxFlags: int = cx.OffFlags

/// Byte offset of Cx.stress (184), a u32.
export const CxStress: int = cx.OffStress

/// Byte offset of Cx.object_state (188), a u32.
export const CxObjectState: int = cx.OffObjectState

/// Byte offset of Cx.hooks (192).
export const CxHooks: int = cx.OffHooks

/// Byte offset of Cx.code (200).
export const CxCode: int = cx.OffCode

// The poke record sits at the agent block's start and the Cx at `BlockCxOffset` in the same block,
// so a poke word's displacement from r15 is its offset in the record minus the Cx's offset in the block:
// computed from `oct_heap.trusted`'s layout rather than hardcoded as -16 and -8. `oct_jit.rt`'s
// run-time layout test checks it against the addresses `AgentBlock.Split` hands out, since `BlockCxOffset` is
// defined directly in `oct_heap.trusted`.

/// Displacement from r15 of the poke record's `native_limit` (-16): the u64 every JIT prologue compares `rsp`
/// against, all ones after a poke.
export const CxNativeLimit: int = trusted.PokeOffNativeLimit - Cast[int](trusted.BlockCxOffset)

/// Displacement from r15 of the poke record's `interrupt` (-8): the u32 flag word a call-free back-edge tests.
export const CxInterrupt: int = trusted.PokeOffInterrupt - Cast[int](trusted.BlockCxOffset)
