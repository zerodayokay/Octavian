// Why: A host needs to distinguish engine releases built with the same Mk compiler.
// What: Octavian's version, without the Git tag prefix.
// How: The shell and documentation read this value. Packaging checks it against the tag.

/// Engine version shared by the Mk API, the command line and the manual.
export const Version: str = "0.5.1-prealpha.6"
