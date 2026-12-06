// Why: The JIT runtime module needs shared region/chunk/granule sizing constants, layout size queries, and a workspace layer witness.
// What: Layer, CodeRegionBytes, CodeChunkBytes, CodeGranuleBytes, MaxCodeRegions, and CxLayoutSize.
// How: Exports fixed virtual code-space geometry constants and aggregates lower-layer Layer() checks.

import glint
import helios
import helios_ir
import helios_x64
import layout
import oct_exec.agents
import oct_exec.runtime
import oct_base.hash
import oct_front.lumen
import oct_front.spectrum.ops
import oct_heap.barrier
import oct_heap.cx
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import oct_object.closure
import oct_object.exotic
import oct_object.protector
import oct_object.realm
import oct_object.shape
import oct_platform.cpu
import oct_platform.fault
import oct_platform.native
import oct_platform.vm
import masm
import masm_x64
import tier

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + glint.Layer() + helios.Layer() + helios_ir.Layer() + helios_x64.Layer() + layout.Layer() + agents.Layer() + runtime.Layer() + hash.Layer() + lumen.Layer() + ops.Layer() + barrier.Layer() + cx.Layer() + stack.Layer() + trusted.Layer() + word.Layer() + closure.Layer() + exotic.Layer() + protector.Layer() + realm.Layer() + shape.Layer() + cpu.Layer() + fault.Layer() + native.Layer() + vm.Layer() + masm.Layer() + masm_x64.Layer() + tier.Layer()
}

/// Target size in bytes of one executable code region (64 MiB).
export const CodeRegionBytes: uint = 64 * 1024 * 1024

/// Target size in bytes of one per-cluster code chunk inside a region (64 KiB).
export const CodeChunkBytes: uint = 64 * 1024

/// Target code object alignment granule in bytes inside a chunk (64 B).
export const CodeGranuleBytes: uint = 64

/// Target maximum number of live code regions per engine (16).
export const MaxCodeRegions: u32 = 16

/// Returns the verified Cx byte size from oct_jit.layout.
export CxLayoutSize(): int {
    return layout.CxSize
}
