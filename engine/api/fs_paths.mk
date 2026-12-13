// Why: An import graph can resolve thousands of distinct modules. Every
// spelling of a file must reuse its live bindings and evaluation state.
// What: An absolute filesystem path index owned by FsModuleHost.
// How: Keep one packed byte store and one row per path. A keyed index
// narrows equality checks. Construction is committed under the host lock.

import oct_base.hash
import oct_exec.agents
import std.atomic
import std.fs
import std.simd

/// The entry module in a filesystem graph. Zero always means no referrer.
export const FsEntryId: u32 = 1
const FsMaxId: int = 0xFFFF_FFFF

struct FsPath {
    off: int
    len: int
    next: u32
}

linear struct FsModuleState {
    data: HeapList[u8]
    paths: HeapList[FsPath]
    heads: HeapMap[u64, u32]
    key: ?hash.Secret
    relative_base: int
}

/// A thread-safe filesystem loader. Register an entry with ResetRoot
/// before installing Hooks. A graph owns its ids until the next reset.
export linear mut view struct FsModuleHost {
    heap: &agents.ProcessHeap
    state: atomic.Spin[FsModuleState] // lock FsModuleHost path-table lock
}

FsModuleState.New(alloc: &Alloc): FsModuleState {
    return FsModuleState(
        data: HeapList[u8].New(alloc),
        paths: HeapList[FsPath].New(alloc),
        heads: HeapMap[u64, u32].New(alloc),
        key: none,
        relative_base: 0,
    )
}

FsModuleState.Free(self, alloc: &Alloc) {
    FsModuleState(data, paths, heads, key: _, relative_base: _) := self
    data.Free(alloc)
    paths.Free(alloc)
    heads.Free(alloc)
}

/// Creates an empty module table without allocating any path storage.
export FsModuleHost.New(heap: &agents.ProcessHeap): FsModuleHost from heap {
    st := FsModuleState.New(heap.Alloc())
    // lock FsModuleHost path-table lock
    return FsModuleHost(heap: heap, state: atomic.Spin[FsModuleState].New(st))
}

/// Discards the complete graph and releases all storage.
export FsModuleHost.Close(self) {
    FsModuleHost(heap, state) := self
    state.Into().Free(heap.Alloc())
}

// Mk's path routines clean dot segments, drive prefixes and UNC roots.
// Keep a slash-separated absolute identity for paths, relative imports
// and file URLs, independent of the spelling used on the command line.
FsCanonicalPath(a: &Arena, io: Io, raw: str): ?str from a {
    if raw.Len() == 0 { return none }
    for c in raw.AsBytes() {
        if c == 0 { return none }
    }
    path := fs.Absolute(a, io, raw) else { return none }
    if Target.os != Os.Windows { return some(path) }
    buf := a.Slice[u8](path.Len()) else { return none }
    for i in 0..path.Len() {
        c := path.AsBytes()[i]
        buf[i] = if c == b'\\' { b'/' } else { c }
    }
    return some(str.From(buf[..]) else { return none })
}

/// Registers root_path as FsEntryId. Prepare a complete replacement
/// before taking the lock, so failure preserves the previous graph.
export FsModuleHost.ResetRoot(&self, a: &Arena, io: Io, root_path: str): bool {
    var sc := a.Sub() else { return false }
    defer sc.Free()
    path := FsCanonicalPath(&sc, io, root_path) else { return false }
    var base := 0
    if !FsIsAbsoluteSpec(root_path) {
        cwd := FsCanonicalPath(&sc, io, ".") else { return false }
        if path.StartsWith(cwd) && path.Len() > cwd.Len() {
            if cwd.EndsWith("/") {
                base = cwd.Len()
            } else if path.AsBytes()[cwd.Len()] == b'/' {
                base = cwd.Len() + 1
            }
        }
    }
    alloc := self.heap.Alloc()
    var fresh := FsModuleState.New(alloc)
    fresh.relative_base = base
    if fresh.Append(alloc, path.AsBytes(), 0) == 0 {
        fresh.Free(alloc)
        return false
    }
    var g := self.state.Lock()
    prev := Replace(g.Mut(), fresh)
    g.Unlock()
    prev.Free(alloc)
    return true
}

FsModuleState.Append(mut self, alloc: &Alloc, bytes: []u8, next: u32): u32 {
    if self.paths.Len() >= FsMaxId { return 0 }
    row := FsPath(off: self.data.Len(), len: bytes.Len(), next: next)
    self.paths.Push(alloc, row) else { return 0 }
    self.data.Extend(alloc, bytes) else {
        _ = self.paths.Pop()
        return 0
    }
    return Trunc[u32](self.paths.Len())
}

FsModuleState.Matches(&self, row: FsPath, bytes: []u8): bool {
    return row.len == bytes.Len() && simd.Equal(self.data.Items()[row.off..row.off + row.len], bytes)
}

// Use full equality even on a 64-bit collision. Publish the index last,
// undoing both appends on allocation failure. No id ever has a partial row.
FsModuleState.Intern(mut self, alloc: &Alloc, digest: u64, bytes: []u8): u32 {
    if self.paths.Len() == 0 { return 0 }
    if self.Matches(self.paths.Items()[0], bytes) { return FsEntryId }
    head := if p := self.heads.Get(&digest) { *p } else { u32(0) }
    var id := head
    for id != 0 {
        row := self.paths.Items()[Cast[int](id) - 1]
        if self.Matches(row, bytes) { return id }
        id = row.next
    }
    off := self.data.Len()
    inserted := self.Append(alloc, bytes, head)
    if inserted == 0 { return 0 }
    self.heads.Set(alloc, digest, inserted) else {
        _ = self.paths.Pop()
        self.data.Truncate(off)
        return 0
    }
    return inserted
}

FsModuleHost.InternPath(&self, path: str, secret: hash.Secret): u32 {
    var g := self.state.Lock()
    defer g.Unlock()
    st := g.Mut()
    // An embedder may share the table across agents with different keys.
    key := st.key else { secret }
    st.key = some(key)
    digest := hash.Sip13Bytes64(path.AsBytes(), key)
    return st.Intern(self.heap.Alloc(), digest, path.AsBytes())
}

// Borrow no bytes from the table after unlock. For a relative CLI entry,
// preserve concise source labels inside the same working directory.
FsModuleHost.CopyPath(&self, mod_id: u32, a: &Arena): ?(path: str, name: str) from a {
    var g := self.state.Lock()
    defer g.Unlock()
    st := g.Ref()
    idx := Cast[int](mod_id) - 1
    if idx < 0 || idx >= st.paths.Len() { return none }
    row := st.paths.Items()[idx]
    buf := a.Slice[u8](row.len) else { return none }
    data := st.data.Items()
    (mut buf[..]).CopyFrom(data[row.off..row.off + row.len])
    path := str.From(buf[..]) else { return none }
    base := st.relative_base
    if base > 0 && path.Len() > base && simd.Equal(path.AsBytes()[0..base], data[0..base]) {
        return some((path: path, name: path[base..]))
    }
    return some((path: path, name: path))
}
