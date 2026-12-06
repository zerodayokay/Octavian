// Why: Helios O2 optimization and extraction need per-target operation cost tables isolated from rules.
//
// What: OpCosts and OpCostsX64.
//
// How: groups instruction classes into integer and floating-point cost fields so target tables
// can price ops uniformly without embedding target numbers inside IR pass logic.

/// One target's operation costs, by class.
export struct OpCosts {
    /// A constant that fits an instruction's immediate.
    export const_imm: u32
    /// A constant that does not: it takes an instruction or a constant-pool load of its own.
    export const_wide: u32
    /// Integer add, subtract, logic, shifts, compares and the moves, tests and conversions between integer forms.
    export int_simple: u32
    /// Integer multiply.
    export int_mul: u32
    /// Integer division and modulus, and their tests.
    export int_div: u32
    /// Double add and multiply, and the other double operations a single instruction does.
    export float_simple: u32
    /// Double division.
    export float_div: u32
    /// Square root.
    export float_sqrt: u32
    /// Double modulus and power, which are library routines.
    export float_libm: u32
    /// A vector operation.
    export vec: u32
}

/// x86-64 operation costs for Helios O2 extraction.
export const OpCostsX64: OpCosts = OpCosts(
    const_imm: 0,
    const_wide: 1,
    int_simple: 1,
    int_mul: 3,
    int_div: 20,
    float_simple: 4,
    float_div: 15,
    float_sqrt: 20,
    float_libm: 20,
    vec: 4,
)
