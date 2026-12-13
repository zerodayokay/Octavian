// Why: Module ids must be stable for the entire graph, including when a
// new path collides with an existing digest or an insertion exhausts memory.
// What: Stable ids, full path comparison, failure atomicity and graph reset.
// How: Force a hash collision and grow a real index on limited fixed heaps.

import oct_base.hash
import std.mem

const PathTestBytes: int = 8192
const PathHeapStep: int = 64
const PathTestRows: int = 2048

test "filesystem module index resolves collisions, grows and resets atomically" (sys: &System) {
    var host := FsModuleHost.New(sys.heap)
    defer host.Close()
    a := sys.arena
    Assert(host.ResetRoot(a, sys.io, "tests/./input.mjs"))
    root := host.CopyPath(FsEntryId, a).Must()
    Assert(root.name == "tests/input.mjs")
    key := hash.Secret.New(1, 2)
    Assert(host.InternPath(root.path, key) == FsEntryId)
    for i in 0..PathTestRows {
        name := a.Fmt("tests/loader/generated-{i}.mts", (i: i)).Must()
        path := FsCanonicalPath(a, sys.io, name).Must()
        Assert(host.InternPath(path, key) == Trunc[u32](i + 2))
    }
    other := hash.Secret.New(2, 1)
    for i in 0..PathTestRows {
        id := Trunc[u32](i + 2)
        name := a.Fmt("tests/loader/generated-{i}.mts", (i: i)).Must()
        found := host.CopyPath(id, a).Must()
        Assert(found.name == name)
        Assert(host.InternPath(found.path, other) == id)
    }
    Assert(!host.ResetRoot(a, sys.io, "bad\0path"))
    Assert(host.CopyPath(FsEntryId, a).Must().path == root.path)
    Assert(host.ResetRoot(a, sys.io, "next.mjs"))
    Assert(host.CopyPath(FsEntryId, a).Must().name == "next.mjs")
    Assert(host.CopyPath(0, a).IsNone() && host.CopyPath(2, a).IsNone())
    Assert(host.InternPath(root.path, key) == 2)

    var st := FsModuleState.New(sys.heap.Alloc())
    defer st.Free(sys.heap.Alloc())
    alloc := sys.heap.Alloc()
    Assert(st.Append(alloc, b"entry", 0) == FsEntryId)
    Assert(st.Intern(alloc, 0, b"alpha") == 2)
    Assert(st.Intern(alloc, 0, b"bravo") == 3)
    Assert(st.Intern(alloc, 0, b"alpha") == 2)
    Assert(st.Intern(alloc, 0, b"bravo") == 3)
}

test "filesystem module index cannot expose a partial path on allocation failure" {
    var failures := 0
    var successes := 0
    for step in 1..PathTestBytes / PathHeapStep {
        var storage: [PathTestBytes]u8 = [0; PathTestBytes]
        fh := mem.FixedHeap.New(mut storage[0..step * PathHeapStep])
        alloc := fh.Alloc()
        var st := FsModuleState.New(alloc)
        defer st.Free(alloc)
        if st.Append(alloc, b"entry", 0) == 0 {
            Assert(st.paths.Len() == 0 && st.data.Len() == 0)
            continue
        }
        if st.Intern(alloc, 1, b"longer/child/module.mjs") == 0 {
            Assert(st.paths.Len() == 1 && st.data.Len() == b"entry".Len())
            Assert(st.heads.Len() == 0)
            Assert(st.Intern(alloc, 1, b"entry") == FsEntryId)
            failures += 1
        } else {
            Assert(st.Intern(alloc, 1, b"longer/child/module.mjs") == 2)
            successes += 1
        }
    }
    Assert(failures > 0 && successes > 0)
}
