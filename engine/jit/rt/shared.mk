// Why: Cluster code regions need a shared entry-stub ID and stub builder for dispatching from the runtime into JIT code.
// What: SharedEntryStubId, EmitEntryStub, and BuildSharedStubs.
// How: Emits the shared entry prologue via masm.Frame.EntryRoute at SharedEntryStubId while reserving BuildSharedStubs until full cluster stub assembly is wired.

import layout
import masm
import masm_x64

/// SharedStubs id of the route-3 entry stub; slots 0 and 1 belong to EnterRay and EnterNative.
export const SharedEntryStubId: u32 = 2

/// Appends the route-3 entry stub to a cluster's SharedStubs assembly, with the returned label at its start.
export EmitEntryStub(code: mut masm_x64.Asm): masm_x64.Label {
    l := code.enc.NewLabel()
    code.enc.Bind(l)
    masm.Frame.EntryRoute(code, true)
    return l
}

/// Builds the cluster-local image to pass to ClusterCode.SetSharedStubs before the first Place.
export BuildSharedStubs(a: &Arena): layout.CompileError!SharedStubsImage from a {
    fail layout.CompileError.Internal() // OCT: stub until both adapters and full SharedStubs installation are wired
}
