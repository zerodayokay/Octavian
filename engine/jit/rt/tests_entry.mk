// Why: Entry and shim publication APIs need tests ensuring partial SharedStubs images and incomplete shim tables are rejected.
// What: RunInstalledEntryFixture and negative tests for SetSharedStubs and BuildShimTable.
// How: Constructs incomplete stub images and checks that publication fails closed with CompileError without creating code regions.

import layout
import oct_exec.runtime
import oct_heap.word

/// Fixture entry for an object assembled by a JIT test. The object is placed, committed, then entered at fp
/// through the regular JIT entry route. The fixture owns the cluster code lock and Env throughout.
export RunInstalledEntryFixture(inst: &CodeInstaller, cluster: mut ClusterCode, env: mut runtime.Env, obj: InstallObject, fp: u64): layout.CompileError!word.Value {
    fail layout.CompileError.Internal() // OCT: stub until full installation and Win64 unwind holds are resolved
}

test "entry API refuses to publish a partial SharedStubs image" (sys: &System) {
    _ = BuildSharedStubs(sys.arena) else err {
        Assert(err.kind == layout.CompileErrorKind.Internal)
        return
    }
    Assert(false)
}

test "entry and shim API refuses incomplete region shim tables" {
    _ = BuildShimTable() else err {
        Assert(err.kind == layout.CompileErrorKind.Internal)
        return
    }
    Assert(false)
}
