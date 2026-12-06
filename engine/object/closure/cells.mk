// Why: captured mutable bindings, TDZ checks, and live module imports require a single-word shared heap box.
// What: CellBytes, OffCellValue, CellLayout, TdzSpecial, NewCell, InitCell, LoadCell, StoreCell, IsTdz, LoadCellChecked, CellCapture, and CaptureCell.
// How: allocates a 16-byte InstanceInternalCell holding one traced Value; TDZ bindings start with TdzSpecial and LoadCellChecked refuses both Hole and Uninitialized before returning the value.

import cell
import elements
import oct_heap.word
import oct_platform.vm

// Closure cells: 16 bytes, word 0 (the cell layout, `cell.InstanceInternalCell`, and the
// gc byte) and one value word at byte 8. A cell is shared by every closure that captures its variable (each holds it as
// an Object-tagged capture word, CL1) and by the declaring frame (its index in a Lumen register). A `let`, `const` or
// class binding's cell holds the TDZ special until its declaration runs (CL5). A module's bindings are these
// cells too: its module environment record holds them in a capture list (`NewCaptureList`), an importing module's
// function captures the exporter's cell, so an import is a live binding, and the module namespace object reads the
// same cell with `LoadCellChecked` (EX7). A cell is engine-internal: its word never reaches JavaScript (V7).

/// Byte size of a closure cell (CL3).
export const CellBytes: u64 = 16

/// Byte offset of a cell's value word (CL3).
export const OffCellValue: u64 = 8

/// The layout id of a closure cell: an internal cell's shape id is its internal instance type.
export const CellLayout: u32 = u32(cell.InstanceInternalCell)

/// The special a cell holds while its binding is in the temporal dead zone (CL5): the hole (special 4), as Lumen
/// writes it (`LdHole` into a TDZ register, then `NewCell`).
/// OCT: uses the hole special (4) as the initial TDZ sentinel written by `NewCell`, matching the bytecode emitter.
export const TdzSpecial: word.Value = word.Hole

/// Allocates a closure cell holding `init` (CL3): `TdzSpecial` for a binding in its temporal dead zone (CL5), or the
/// binding's first value. Never a sentinel (CT9.1). `init` is held across the allocation, so it is a word no
/// collection moves (a special, a Number); a cell reference is installed after the allocation instead, read again from
/// its rooted place (`InitCell`).
export NewCell(h: mut elements.ObjectHeap, init: word.Value): vm.Error!u32 {
    if word.IsSentinel(init) {
        fail vm.RangeError
    }
    init_r := elements.PushWordRoot(h.root_scope, init)
    defer init_r.Pop()
    idx := try h.Alloc(CellBytes, CellLayout, 0)
    if !h.InitValue(idx, CellBytes, OffCellValue, init_r.Get()) {
        fail vm.RangeError
    }
    return idx
}

/// Installs `v` as new cell `c`'s first value (`NewCell`'s install step): an initializing store, which needs no
/// barrier since nothing allocated since `c` did (BR4). False for a sentinel (CT9.1).
export InitCell(h: mut elements.ObjectHeap, c: u32, v: word.Value): bool {
    if word.IsSentinel(v) {
        return false
    }
    return h.InitValue(c, CellBytes, OffCellValue, v)
}

/// Reads cell `c`'s value word as stored: `TdzSpecial` while its binding is in the TDZ (CL5). `LdCell`'s read, for a
/// binding Prism proved initialized; `LoadCellChecked` is the TDZ-checking one.
export LoadCell(h: &elements.ObjectHeap, c: u32): word.Value {
    return h.LoadValue(c, CellBytes, OffCellValue)
}

/// Stores `v` into cell `c`: a reference store through the barrier (CL3, CT6), the store of `StCell` and of a binding's
/// initialization (CL5). A cell is an engine-internal place, so any special may be stored (the TDZ special, a derived
/// constructor's captured `this` before `super()`); a sentinel never is.
export StoreCell(h: mut elements.ObjectHeap, c: u32, v: word.Value): bool {
    if word.IsSentinel(v) {
        return false
    }
    return h.StoreValue(c, CellBytes, OffCellValue, v)
}

/// Returns true when `v` marks a binding in its temporal dead zone (CL5): the hole this module writes (`TdzSpecial`)
/// or the uninitialized special (5) written by script-scope TDZ bindings, in one compare since the two
/// differ only in bit 0; neither is a JavaScript value.
/// neither leaves `LoadCellChecked`.
/// OCT: accepts both hole and uninitialized TDZ markers in `LoadCellChecked` so script-scope and closure TDZs agree.
/// special, at no extra cost.
export IsTdz(v: word.Value): bool {
    return (v | 1) == word.Uninitialized
}

/// Reads cell `c` for `LdCellChecked` (CL5): its value, or none while its binding is in the TDZ, where the caller throws
/// a ReferenceError. The TDZ special never leaves this function, so it cannot reach a JavaScript-visible place
/// (V7, LB2).
export LoadCellChecked(h: &elements.ObjectHeap, c: u32): ?word.Value {
    v := LoadCell(h, c)
    return if IsTdz(v) { none } else { some(v) }
}

/// The capture word of cell `c` (CL1): its cage index boxed with the Object tag, which the tracer follows like any
/// reference and HV1 allows only in capture positions and internal layouts (V7).
export CellCapture(c: u32): word.Value {
    return word.EncodeObjectUnchecked(c)
}

/// The cell a capture word names (CL1): the inverse of `CellCapture`.
export CaptureCell(w: word.Value): u32 {
    return word.RefIndex(w)
}
