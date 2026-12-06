// Why: `gen octavian.Class` emits descriptors and trace callbacks that must resolve cleanly
// from both workspace members and external packages importing `octavian` as a path dependency.
// What: `BrandSlotDesc`, `NativeClassMethod`, `EmptyNativeClassMethods`, `EmbedderVisitor`,
// `NativeTraceFn`, and `NativeClassDesc` (re-exported by `octavian`).
// How: Pure value and iterative-worklist types over `oct_exec.runtime` and `oct_heap.word`.

import exec_rt = runtime
import oct_heap.word

/// Re-exported `runtime.Env` for generated `gen octavian.Bind` and `gen octavian.Class` wrappers.
export type NativeEnv = exec_rt.Env

/// Descriptor for an inline `BrandSlot` native-class property.
/// `member_offset` is `32 + 8 * slot_index`, 8-byte aligned and `>= 32`.
export struct BrandSlotDesc {
    export name: str
    export slot_index: u32
    export member_offset: u64
    export has_getter: bool
    export has_setter: bool
    export is_ref_slot: bool
    export is_weak_slot: bool
}

/// Native method descriptor attached to a native class's prototype.
export struct NativeClassMethod {
    export name: str
    export arity: u32
    export native_fn: exec_rt.NativeFn
}

/// Shared empty method slice spliced by `gen octavian.Class` so generated descriptors never return a local slice.
export const EmptyNativeClassMethods: []NativeClassMethod = []

/// Iterative embedder GC trace visitor using an explicit worklist with zero call-stack recursion.
export view struct EmbedderVisitor {
    worklist: List[u32]
    visited: Map[u32, bool]
    visited_count: u32
    traced_edges: u32
}

/// Constructs an empty iterative `EmbedderVisitor` backed by arena `a`.
export EmbedderVisitor.New(a: &Arena): EmbedderVisitor from a {
    return EmbedderVisitor(
        worklist: List[u32].New(a),
        visited: Map[u32, bool].New(a),
        visited_count: 0,
        traced_edges: 0,
    )
}

/// Records a `Member` JS value edge during iterative tracing.
/// Object edges are counted and queued onto the worklist if not yet visited.
export EmbedderVisitor.VisitValue(mut self, v: word.Value) {
    if !word.IsReference(v) {
        return
    }
    self.traced_edges = self.traced_edges +% 1
    if !word.IsObject(v) {
        return
    }
    idx := word.RefIndex(v)
    if self.visited.Get(&idx).IsSome() {
        return
    }
    self.visited.Set(idx, true) else { return }
    self.worklist.Push(idx) else {}
}

/// Pops the next queued object index from `self`'s worklist and increments `visited_count`.
export EmbedderVisitor.PopWork(mut self): ?u32 {
    idx := self.worklist.Pop() else { return none }
    self.visited_count = self.visited_count +% 1
    return some(idx)
}

/// Returns `(visited_objects, traced_edges)` accumulated so far.
export EmbedderVisitor.Stats(&self): (visited: u32, edges: u32) {
    return (visited: self.visited_count, edges: self.traced_edges)
}

/// Iterative embedder trace callback for a native class.
export type NativeTraceFn = fn(mut EmbedderVisitor, &exec_rt.Env, u32): void

/// Complete native class descriptor emitted by `gen octavian.Class(T)`.
export struct NativeClassDesc {
    export name: str
    export parent_name: str
    export member_count: u32
    export weak_slot_mask: u64
    export has_external: bool
    export brand_slots: []BrandSlotDesc
    export methods: []NativeClassMethod
    export ctor: ?exec_rt.NativeFn
    export trace: ?NativeTraceFn
}
