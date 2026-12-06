// Why: Helios O1 and O2 inlining passes need bounded callee size, depth, total growth, and target limits.
//
// What: InlineO1CalleeBytes, InlineO1Depth, InlineO1TotalRatio, InlineO1TotalBytes, InlineO1Targets,
// and the corresponding InlineO2* constants.
//
// How: exposes separate O1 and O2 compile-time budget constants consumed by the shared graph inliner.

/// O1: maximum bytecode bytes an inlined callee may have.
export const InlineO1CalleeBytes: u32 = 96

/// O1: maximum inlining depth, with the compiled root function at depth 0.
export const InlineO1Depth: u8 = 3

/// O1: maximum ratio of total inlined bytecode to the root function's bytecode.
export const InlineO1TotalRatio: u32 = 4

/// O1: maximum total inlined bytecode bytes in a single compile.
export const InlineO1TotalBytes: u32 = 2000

/// O1: maximum call targets an inlined site's feedback may name.
export const InlineO1Targets: u8 = 1

/// O2: maximum bytecode bytes an inlined callee may have.
export const InlineO2CalleeBytes: u32 = 512

/// O2: maximum inlining depth.
export const InlineO2Depth: u8 = 6

/// O2: maximum ratio of total inlined bytecode to the root function's bytecode.
export const InlineO2TotalRatio: u32 = 8

/// O2: maximum total inlined bytecode bytes in a single compile.
export const InlineO2TotalBytes: u32 = 10000

/// O2: maximum call targets a polymorphically inlined site's feedback may name.
export const InlineO2Targets: u8 = 4
