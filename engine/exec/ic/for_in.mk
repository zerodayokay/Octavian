// Private packed array shared by Ray's iterator and the Glint fast path.
// A shape of zero means each step must consult the receiver again.

/// The object being enumerated.
export const ForInObject: i32 = 0
/// The next slot to visit.
export const ForInPos: i32 = 1
/// The verified receiver shape when the keys were collected, or zero.
export const ForInShape: i32 = 2
/// The first cached key. The array length is the end position.
export const ForInKeys: i32 = 3
