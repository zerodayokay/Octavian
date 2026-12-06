// Why: First-install staging needs resolved EnterRay and EnterNative addresses from a cluster's committed SharedStubs copy.
// What: StagedEntryAdapters and ClusterCode.StageEntryAdapters.
// How: Looks up EnterRay, EnterNative, and the shared entry stub inside a region's SharedStubs copy under the cluster code lock and verifies ascending address order.

import layout
import oct_heap.trusted
import oct_platform.vm
import masm

/// Entry-adapter targets resolved from one committed cluster SharedStubs copy during first-install staging.
export struct StagedEntryAdapters {
    export ray: u64
    export native: u64
}

/// Resolves both adapters from the requested region's committed SharedStubs record. Hold the cluster code lock.
/// The staging lookup does not authorize an entry-table write or prove the copy's retirement lifetime.
export ClusterCode.StageEntryAdapters(&self, table: &trusted.CodeTable, region_base: u64): layout.CompileError!StagedEntryAdapters {
    ray := self.SharedStubAddr(region_base, masm.SharedStubId.EnterRay.Id()) else { fail layout.CompileError.Internal() }
    native := self.SharedStubAddr(region_base, masm.SharedStubId.EnterNative.Id()) else { fail layout.CompileError.Internal() }
    entry := self.SharedStubAddr(region_base, SharedEntryStubId) else { fail layout.CompileError.Internal() }
    if ray == 0 || ray >= native || native >= entry {
        fail layout.CompileError.Internal()
    }
    range := vm.CodeMapLookup(ray) else { fail layout.CompileError.Internal() }
    if range.start != ray || entry >= range.end || range.cluster_id != self.cluster_id ||
        range.end - ray != Cast[u64](self.st.stubs.code.Len()) {
        fail layout.CompileError.Internal()
    }
    object := table.GetCodeObject(range.code_index) else { fail layout.CompileError.Internal() }
    if object.Kind() != trusted.CodeKindSharedStubs || object.CodeIndex() != range.code_index || object.EntryAddr() != ray {
        fail layout.CompileError.Internal()
    }
    for rec in self.Records() {
        if rec.kind == trusted.CodeKindSharedStubs && rec.code_index == range.code_index &&
            rec.chunk.RegionChunk().Base() == region_base && rec.Start() == ray && rec.End() == range.end {
            return StagedEntryAdapters(ray: ray, native: native)
        }
    }
    fail layout.CompileError.Internal()
}
