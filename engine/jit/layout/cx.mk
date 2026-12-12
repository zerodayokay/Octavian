import oct_heap.cx
import oct_heap.trusted

// The Cx's fields, as displacements from r15 (11-contracts.md CT1's context table, CT2; ), from oct_heap.cx's
// `mem.OffsetOf` consts, and the poke record's two words at their negative displacements from r15 (CT1's poke-record
// table, , ), from oct_heap.trusted's agent block. A displacement in -128..127 takes the 1-byte form and any
// other the 4-byte form (12-jit.md 3.3): the Cx keeps the words generated code reads on hot paths below 128 (L4-11's
// re-layout), which tests_layout.mk asserts field by field. Word 168 holds `Cx.mega_prop_table` (cold disp32; ).

/// Total size in bytes of oct_heap.cx.Cx (232, CT1, J4).
export const CxSize: int = cx.CxSize

/// Byte offset of Cx.cage_base (0); generated code holds it in r14 and reads the field only to load r14.
export const CxCageBase: int = cx.OffCageBase

/// Byte offset of Cx.realm (8): the realm record's address, read by the dependency test (12-jit.md 3.9).
export const CxRealm: int = cx.OffRealm

/// Byte offset of Cx.vm_sp (16).
export const CxVmSp: int = cx.OffVmSp

/// Byte offset of Cx.vm_limit (24).
export const CxVmLimit: int = cx.OffVmLimit

/// Byte offset of Cx.js_depth (32), a u32: every JS prologue's increment and epilogue's decrement (12-jit.md 3.9).
export const CxJsDepth: int = cx.OffJsDepth

/// Byte offset of Cx.js_depth_limit (36), a u32: every JS prologue's compare (12-jit.md 3.9).
export const CxJsDepthLimit: int = cx.OffJsDepthLimit

/// Byte offset of Cx.vm_base (40): every VM offset made an address, Glint's `rbx` reload after a call (12-jit.md 3.8).
export const CxVmBase: int = cx.OffVmBase

/// Byte offset of Cx.exit_fp (48).
export const CxExitFp: int = cx.OffExitFp

/// Byte offset of Cx.exit_pc (56).
export const CxExitPc: int = cx.OffExitPc

/// Byte offset of Cx.tier_budget (64): the base of the agent's tier-budget table, read by every budget decrement
/// (12-jit.md 4.3, 4.6, 8.1).
export const CxTierBudget: int = cx.OffTierBudget

/// Byte offset of Cx.satb_cursor (72): read and written by the barrier's inline SATB append (CT6.2).
export const CxSatbCursor: int = cx.OffSatbCursor

/// Byte offset of Cx.alloc_top (80).
export const CxAllocTop: int = cx.OffAllocTop

/// Byte offset of Cx.alloc_limit (88).
export const CxAllocLimit: int = cx.OffAllocLimit

/// Byte offset of Cx.barrier_state (96), a u32: the first test of every barrier fast path (CT6.2).
export const CxBarrierState: int = cx.OffBarrierState

/// Byte offset of Cx.lumen_pc (100): the innermost Ray frame's bytecode offset (RQ1, ).
export const CxLumenPc: int = cx.OffLumenPc

/// Byte offset of Cx.code_table (104).
export const CxCodeTable: int = cx.OffCodeTable

/// Byte offset of Cx.shape_table (112).
export const CxShapeTable: int = cx.OffShapeTable

/// Byte offset of Cx.lumen_fp (120).
export const CxLumenFp: int = cx.OffLumenFp

/// Byte offset of Cx.satb_limit (128): one compare after a SATB append, while marking only (CT6.2).
export const CxSatbLimit: int = cx.OffSatbLimit

/// Byte offset of Cx.stack_limit (136): the prologue's `limit_slow` only (12-jit.md 3.9).
export const CxStackLimit: int = cx.OffStackLimit

/// Byte offset of Cx.entry_top (144): the entry stub only (CT1.4).
export const CxEntryTop: int = cx.OffEntryTop

/// Byte offset of Cx.pending (152): throw and catch paths (CT9.4).
export const CxPending: int = cx.OffPending

/// Byte offset of Cx.collect_due (160), a u64: the collection-due word a poll may test ( (D9)); cold, since the
/// frame loop tests it in Mk code and generated code's polls return to the frame loop (02 AL3).
export const CxCollectDue: int = cx.OffCollectDue

/// Byte offset of Cx.mega_prop_table (168): base address of the agent's 2-way Megamorphic Property Cache .
export const CxMegaPropTable: int = cx.OffMegaPropTable

/// Byte offset of Cx.agent_id (176), a u32: exit stubs (CT4.5).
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

/// The current agent's Ray property IC table (208).
export const CxRayProps: int = cx.OffRayProps

/// The current IC table's site index mask (216).
export const CxRayPropMask: int = cx.OffRayPropMask

/// Lazy function prototype accesses need the ordinary miss path (220).
export const CxPrototypeAtom: int = cx.OffPrototypeAtom

/// Pointer to the borrowed table of ASCII string roots.
export const CxAsciiUnits: int = cx.OffAsciiUnits

/// The largest index into Cx.ascii_units.
export const AsciiUnitMask: i32 = Trunc[i32](cx.AsciiUnitCount - 1)

// The poke record sits at the agent block's start and the Cx at `BlockCxOffset` in the same block
// (oct_heap.trusted's agent_block.mk), so a poke word's displacement from r15 is its offset in the record less the
// Cx's offset in the block: computed from trusted's layout, never written as -16 and -8 (C1's Q5). oct_jit.rt's
// run-time layout test checks it against the addresses `AgentBlock.Split` hands out, since BlockCxOffset is a value
// trusted writes by hand.

/// Displacement from r15 of the poke record's `native_limit` (-16): the u64 every JIT prologue compares `rsp`
/// against (12-jit.md 3.9; CT1.7), all ones after a poke (CT11.7).
export const CxNativeLimit: int = trusted.PokeOffNativeLimit - Cast[int](trusted.BlockCxOffset)

/// Displacement from r15 of the poke record's `interrupt` (-8): the u32 flag word a call-free back-edge tests
/// (12-jit.md 4.6; CT11.2).
export const CxInterrupt: int = trusted.PokeOffInterrupt - Cast[int](trusted.BlockCxOffset)
