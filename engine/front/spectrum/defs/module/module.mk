// Why: ES module variable, import.meta, dynamic import, and isolated import-cell opcodes need Spectrum
// definitions.
//
// What: Layer and Sem builders for LdModuleVar, StModuleVar, ImportMeta, DynamicImport, and
// ImportCell.
//
// How: builds runtime-fallback Sem definitions for module operations and lowers ImportCell through
// GenericLdCellChecked.

import spectrum.defs
import spectrum.ops
import spectrum.sem

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + defs.Layer() + ops.Layer()
}

/// Spectrum definition for LdModuleVar: lowers through its generic runtime fallback.
export LdModuleVar(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.LdModuleVar, "GenericLdModuleVar")
}

/// Spectrum definition for StModuleVar: lowers through its generic runtime fallback.
export StModuleVar(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.StModuleVar, "GenericStModuleVar")
}

/// Spectrum definition for ImportMeta: lowers through its generic runtime fallback.
export ImportMeta(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.ImportMeta, "GenericImportMeta")
}

/// Spectrum definition for DynamicImport: lowers through its generic runtime fallback.
export DynamicImport(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.DynamicImport, "GenericDynamicImport")
}

/// Spectrum definition for isolated `ImportCell` load: lowers through `Op.LdCellChecked`
/// with `ImportCell` capture metadata and delegates via `GenericLdCellChecked` to the running agent's private
/// import-cell table (`NeedsEnv` -> `runtime.LoadImportCell`).
export ImportCell(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.LdCellChecked, "GenericLdCellChecked")
}

/// The linker stops here after instantiating the module's function declarations.
export ModuleBody(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.ModuleBody, "GenericModuleBody")
}
