// Why: Implements the deterministic model heap used by the Helios IR interpreter to catch unsound load/store and aliasing optimizations.
// What: `ModelClass`, header offset constants (`HeaderShape`..`HeaderCallable`), `ModelRealm`, and `Model` (`New`, `ForceCall`, `Read`, `Write`, `Call`, `Atomic`, `Alloc`, `SameState`).
// How: Keyed by `(ModelClass, base, index)` with alias-class clock stamps so writes/calls/atomics clobber aliasing classes (including all typed-array classes) to deterministic seed-derived unconstrained values while keeping immutable metadata constant.

import helios_ir
import layout
import oct_heap.cage

/// The kind of location a model cell is.
export enum ModelClass: u8 {
    /// Field `b` (a byte offset) of object `a`; word 0's shape id and kind byte are the fields at `cage.OffShapeId`
    /// and `cage.OffAux8` (the cells `HeaderShape` and `HeaderKind` name).
    Field
    /// Element `b` of elements store `a`.
    Element
    /// Byte `a` of the data cage (`b` is 0): typed-array memory (interp_typed.mk).
    Typed
    /// The word at address `a` (`b` is 0).
    Raw
    /// Global cell `a` of the realm, or intrinsic `a` with `b` 1.
    Global
    /// A header word `b` of object `a`: `HeaderShape`, `HeaderKind`, `HeaderFunction`, `HeaderRealm`,
    /// `HeaderDetached`, `HeaderBrand`, `HeaderCallable`.
    Header
    /// A string's length (`b` 0) or its code unit `b - 1`, of string `a`: immutable.
    String
    /// Cell `a` of the Lumen frame an OSR entry reads (`OsrValue`).
    Frame
}

/// `Header` word: the shape id (`CheckShape`), word 0's field at `cage.OffShapeId`, which `SetShape`'s `StoreField`
/// writes and `LoadShape`'s `LoadField` reads.
export const HeaderShape: u64 = 0
/// `Header` word: the elements kind (`CheckElementsKind`), word 0's kind byte at `cage.OffAux8` (masked by
/// `cage.KindMask`).
export const HeaderKind: u64 = 1
/// `Header` word: a closure's function index (`CheckFunction`); immutable.
export const HeaderFunction: u64 = 2
/// `Header` word: a closure's realm (`CheckSameRealm` compares it with `ModelRealm`); immutable.
export const HeaderRealm: u64 = 3
/// `Header` word: nonzero when a typed array is detached or resized (`CheckNotDetached`).
export const HeaderDetached: u64 = 4
/// `Header` word: a native wrapper's brand id (`CheckBrandRange`).
export const HeaderBrand: u64 = 5
/// `Header` word: nonzero when an object is callable (`TypeOf`); immutable.
export const HeaderCallable: u64 = 6

/// The model's `cx.realm`.
export const ModelRealm: u64 = 1

// One written cell.
struct ModelCell {
    class: ModelClass
    a: u64
    b: u64
    value: u64
    // The clock (`Model.epoch`) when it was written, and the classes it was written under.
    stamp: u32
    locs: helios_ir.LocSet
}

// A call's result a test fixed (`Model.ForceCall`).
struct ModelForced {
    ordinal: u32
    value: u64
}

/// The model heap and the run's limits.
export view struct Model {
    cells: List[ModelCell]
    // Per location class: the clock of the last call or Atomic that may have written it.
    clobbered: mut []u32
    forced: List[ModelForced]
    // The clock: one tick per call or `Atomic` node, the writes that clobber classes; `calls` counts the calls
    // alone, for `ForceCall`.
    epoch: u32
    calls: u32
    allocs: u32
    seed: u64
    /// Nodes the run may still execute; a run that uses them up ends with `OutOfFuel`.
    export fuel: int
}

/// An empty model in `a`: `seed` picks the unconstrained values, `fuel` bounds the nodes a run executes.
export Model.New(a: &Arena, seed: u64, fuel: int): layout.CompileError!Model from a {
    var clobbered := a.Slice[u32](64) else { fail helios_ir.LimitError() }
    return Model(cells: List[ModelCell].New(a), clobbered: clobbered, forced: List[ModelForced].New(a), epoch: 0, calls: 0, allocs: 0, seed: seed, fuel: fuel)
}

/// Makes the `ordinal`-th call of the run (1 for the first) return `value`, whatever the seed would give: a test of
/// an exceptional path forces `word.Exc` or `word.Term`.
export Model.ForceCall(mut self, ordinal: u32, value: u64): layout.CompileError!void {
    self.forced.Push(ModelForced(ordinal: ordinal, value: value)) else { fail helios_ir.LimitError() }
}

// The value a test forced for call `ordinal`, or none.
Model.Forced(&self, ordinal: u32): ?u64 {
    for f in &self.forced {
        if f.ordinal == ordinal {
            return some(f.value)
        }
    }
    return none
}

// The cell a key names: `HeaderShape` and `HeaderKind` are word 0's fields (see ModelClass.Field).
ModelKey(class: ModelClass, a: u64, b: u64): ModelCellKey {
    if class == ModelClass.Header && b == HeaderShape {
        return ModelCellKey(class: ModelClass.Field, a: a, b: cage.OffShapeId)
    }
    if class == ModelClass.Header && b == HeaderKind {
        return ModelCellKey(class: ModelClass.Field, a: a, b: cage.OffAux8)
    }
    return ModelCellKey(class: class, a: a, b: b)
}

// A cell's key.
struct ModelCellKey {
    class: ModelClass
    a: u64
    b: u64
}

// True for the cells no write of the program changes once made (see the file comment): a call leaves them.
ModelImmutable(k: &ModelCellKey): bool {
    if k.class == ModelClass.String {
        return true
    }
    return k.class == ModelClass.Header && (k.b == HeaderFunction || k.b == HeaderRealm || k.b == HeaderCallable)
}

// SplitMix64's finalizer: a well-mixed deterministic value of `x`.
InterpMix(x: u64): u64 {
    var z := x +% 0x9E37_79B9_7F4A_7C15
    z = (z ^ (z >> 30)) *% 0xBF58_476D_1CE4_E5B9
    z = (z ^ (z >> 27)) *% 0x94D0_49BB_1331_11EB
    return z ^ (z >> 31)
}

// The latest stamp of any class in `locs`.
Model.StampOf(&self, locs: helios_ir.LocSet): u32 {
    var best: u32 = 0
    var bits := locs.bits
    var i := 0
    for bits != 0 {
        if (bits & 1) != 0 && self.clobbered[i] > best {
            best = self.clobbered[i]
        }
        bits >>= 1
        i += 1
    }
    return best
}

// The index of the cell with this key, or -1.
Model.Find(&self, class: ModelClass, a: u64, b: u64): int {
    var i := self.cells.Len() - 1
    for i >= 0 {
        c := &self.cells[i]
        if c.class == class && c.a == a && c.b == b {
            return i
        }
        i -= 1
    }
    return -1
}

/// The value at (`class`, `a`, `b`) read under `locs`: the cell's value when it is immutable or no call that may
/// write one of its or `locs`' classes came after it was written, else an unconstrained value.
export Model.Read(&self, class: ModelClass, a: u64, b: u64, locs: helios_ir.LocSet): u64 {
    k := ModelKey(class, a, b)
    fixed := ModelImmutable(&k)
    i := self.Find(k.class, k.a, k.b)
    if i >= 0 {
        c := &self.cells[i]
        if fixed || c.stamp >= self.StampOf(c.locs.Union(locs)) {
            return c.value
        }
    }
    // Immutable memory never changes, so its unconstrained value ignores the calls.
    stamp := if fixed { 0 } else { self.StampOf(locs) }
    return InterpMix(self.seed ^ InterpMix(u64(u8(k.class)) ^ InterpMix(k.a ^ InterpMix(k.b ^ InterpMix(u64(stamp))))))
}

/// Writes `value` at (`class`, `a`, `b`) under `locs`.
export Model.Write(mut self, class: ModelClass, a: u64, b: u64, locs: helios_ir.LocSet, value: u64): layout.CompileError!void {
    k := ModelKey(class, a, b)
    i := self.Find(k.class, k.a, k.b)
    cell := ModelCell(class: k.class, a: k.a, b: k.b, value: value, stamp: self.epoch, locs: locs)
    if i >= 0 {
        self.cells[i] = cell
        return
    }
    self.cells.Push(cell) else { fail helios_ir.LimitError() }
}

/// A call: stamps every class of `locs`, and every typed-array class (no buffer is
/// proved unshared), as written, and returns a mix of the seed and the call's ordinal, from which the interpreter
/// picks the call's unconstrained result.
export Model.Call(mut self, locs: helios_ir.LocSet): u64 {
    self.calls +%= 1
    self.Clobber(locs)
    return InterpMix(self.seed ^ 0xCA11_0000_0000_0000 ^ u64(self.calls))
}

/// An `Atomics` operation as a conservative seq-cst write: it writes
/// every typed-array class and the node's set, and returns an unconstrained value, a mix of the seed and the clock.
/// It takes no call ordinal, so `ForceCall`'s numbering counts calls alone.
export Model.Atomic(mut self, locs: helios_ir.LocSet): u64 {
    self.Clobber(locs)
    return InterpMix(self.seed ^ 0xA70_0000_0000_0000 ^ u64(self.epoch))
}

// Ticks the clock and stamps every class of `locs` and every typed-array class as written at the new time.
Model.Clobber(mut self, locs: helios_ir.LocSet) {
    self.epoch +%= 1
    var bits := locs.Union(helios_ir.LocSet.TypedArrays()).bits
    var i := 0
    for bits != 0 {
        if (bits & 1) != 0 {
            self.clobbered[i] = self.epoch
        }
        bits >>= 1
        i += 1
    }
}

/// A fresh cage index for an allocation: distinct from every earlier one of the run and from the small indexes a
/// test hands in as operands.
export Model.Alloc(mut self): u32 {
    self.allocs +%= 1
    return 0x4000_0000 | self.allocs
}

/// True when `self` and `other` hold the same value at every key either wrote (the heaps two runs leave agree).
export Model.SameState(&self, other: &Model): bool {
    for c in &self.cells {
        if other.Read(c.class, c.a, c.b, helios_ir.LocSet.Empty()) != self.Read(c.class, c.a, c.b, helios_ir.LocSet.Empty()) {
            return false
        }
    }
    for c in &other.cells {
        if other.Read(c.class, c.a, c.b, helios_ir.LocSet.Empty()) != self.Read(c.class, c.a, c.b, helios_ir.LocSet.Empty()) {
            return false
        }
    }
    return true
}
