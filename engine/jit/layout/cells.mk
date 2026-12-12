import oct_heap.cage
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.string

// Cage cells as generated code addresses them, `[r14 + index * 8 + field]` (12-jit.md 3.2, 2.5; 01-values-objects.md).
// A cage cell is words in the cage, not a Mk value, so no `mem.OffsetOf` names its fields: each const here is the
// owner module's own exported const, the one its accessors use, so the two cannot drift. A cell layout change is the
// owner's, made in 01 first (12-jit.md 2.5).

// ----- Every cell's header and an ordinary object's (oct_heap.cage, 01 O1, ). -----

/// Bytes of the header word every cell starts with (8).
export const CellHeaderBytes: int = Cast[int](cage.CellHeaderBytes)

/// Bytes of an ordinary object's header: the header word, then the elements and overflow indexes (16).
export const ObjectHeaderBytes: int = Cast[int](cage.ObjectHeaderBytes)

/// The shape id, a u32: the word an IC template's shape guard compares (0; 12-jit.md 4.5 step 5).
export const ObjShapeId: int = Cast[int](cage.OffShapeId)

/// The header's aux8 byte (4).
export const ObjAux8: int = Cast[int](cage.OffAux8)

/// The header's GC byte (5).
export const ObjGc: int = Cast[int](cage.OffGc)

/// The header's aux16 halfword (6).
export const ObjAux16: int = Cast[int](cage.OffAux16)

/// The elements store's cage index, a u32 (8).
export const ObjElements: int = Cast[int](cage.OffElements)

/// The overflow (out-of-line slots) cell's cage index, a u32 (12).
export const ObjOverflow: int = Cast[int](cage.OffOverflow)

/// Byte offset of the 32-bit slot capacity in an O7 overflow backing store (12).
export const OverflowCap: int = Cast[int](cell.OffOverflowCap)

/// Header size in bytes of an O7 overflow backing store, where slot 0 begins (16).
export const OverflowHeaderBytes: int = Cast[int](cell.OverflowHeaderBytes)

// ----- The elements store (oct_object.elements, 01 E3, E11). -----

/// The store's length, a u32 (8).
export const ElemsLength: int = Cast[int](elements.OffStoreLength)

/// The store's capacity, a u32 (12).
export const ElemsCapacity: int = Cast[int](elements.OffStoreCapacity)

/// The store's start, a u32: slot i is at ElemsHeaderBytes + 8 ((start + i) mod 2^32) (16; 12-jit.md 2.5).
export const ElemsStart: int = Cast[int](elements.OffStoreStart)

/// Bytes of the store's header, where slot 0 begins (24).
export const ElemsHeaderBytes: int = Cast[int](elements.StoreHeaderBytes)

/// An Array's `length`, its in-object word (16).
export const ArrayLength: int = Cast[int](elements.OffArrayLength)

/// Elements kind code `KindPackedAny` (6).
export const ElemsKindPackedAny: int = Cast[int](elements.KindPackedAny)

/// Elements kind code `KindHoleyAny` (7).
export const ElemsKindHoleyAny: int = Cast[int](elements.KindHoleyAny)

/// Elements kind code `KindTypedUint32` (`Uint32Array`, 18).
export const ElemsKindTypedUint32: int = Cast[int](elements.KindTypedFirst +% 6)

/// Internal layout id `LayoutInt32Store` (250) for packed Int32 elements and ArrayBuffer backing stores.
export const ElemsLayoutInt32Store: int = Cast[int](elements.LayoutInt32Store)

/// Internal layout id `LayoutAnyStore` (254) for tagged value elements stores.
export const ElemsLayoutAnyStore: int = Cast[int](elements.LayoutAnyStore)

// ----- Strings (oct_object.string, 01 6.1). -----

/// A string's UTF-16 length, a u32 (8).
export const StrUnits: int = Cast[int](string.OffUnits)

/// A string's hash, or its array index's value, a u32 (12).
export const StrHash: int = Cast[int](string.OffHash)

/// A string's length in bytes, a u32 (16).
export const StrByteLen: int = Cast[int](string.OffByteLen)

/// A `ref32`: a flat string's breadcrumb, a rope's left, a slice's parent or a thin string's target (20).
export const StrRef: int = Cast[int](string.OffRef)

/// A flat string's first data byte (24).
export const StrData: int = Cast[int](string.OffData)

/// Bias added to a flat string's byte count before rounding down to a cell word.
export const FlatStringSizeBias: int = StrData + CellHeaderBytes - 1

// ----- Closures (oct_object.closure, 01 CL1). -----

/// The function index the closure runs, the guard of `Function` speculation and the code-table index of a call
/// (16; 12-jit.md 2.4, J5).
export const ClosureFunctionIndex: int = Cast[int](closure.OffFunctionIndex)

/// The closure's capture count (24).
export const ClosureCaptureCount: int = Cast[int](closure.OffCaptureCount)

/// The closure's home object (32).
export const ClosureHomeObject: int = Cast[int](closure.OffHomeObject)

/// Capture 0; capture j is 8 j higher (40; 12-jit.md 2.5).
export const ClosureFirstCapture: int = Cast[int](closure.OffFirstCapture)

/// A closure cell's value word, which a captured `let`, `const` or module binding is read and written through
/// (8; 01 CL3).
export const CaptureCellValue: int = Cast[int](closure.OffCellValue)
