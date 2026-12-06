// Why: Core oct_jit.rt geometry constants and layout queries need a sanity test.
// What: Unit test verifying Layer, CodeRegionBytes, CodeChunkBytes, CodeGranuleBytes, MaxCodeRegions, and CxLayoutSize.
// How: Asserts expected constant values and non-zero layout/layer invariants.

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

test "rt L0 skeleton constants layout size and layer" {
    expected_layer := 1 + glint.Layer() + helios.Layer() + helios_ir.Layer() + helios_x64.Layer() + layout.Layer() + agents.Layer() + runtime.Layer() + hash.Layer() + lumen.Layer() + ops.Layer() + barrier.Layer() + cx.Layer() + stack.Layer() + trusted.Layer() + word.Layer() + closure.Layer() + exotic.Layer() + protector.Layer() + realm.Layer() + shape.Layer() + cpu.Layer() + fault.Layer() + native.Layer() + vm.Layer() + masm.Layer() + masm_x64.Layer() + tier.Layer()
    Assert(Layer() == expected_layer)
    Assert(CxLayoutSize() == 208)
    Assert(CxLayoutSize() == layout.CxSize)

    Assert(CodeRegionBytes == 67_108_864)
    Assert(CodeChunkBytes == 65_536)
    Assert(CodeGranuleBytes == 64)
    Assert(MaxCodeRegions == 16)
    Assert(CodeRegionBytes % CodeChunkBytes == 0)
    Assert(CodeChunkBytes % CodeGranuleBytes == 0)
    Assert(CodeRegionBytes / CodeChunkBytes == 1024)
    Assert(CodeChunkBytes / CodeGranuleBytes == 1024)
}
