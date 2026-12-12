// Why: Defines the `oct_base` workspace package manifest at the lowest engine layer.
// What: `Package` descriptor for `oct_base` targeting Mk 0.11.
// How: Has no internal engine dependencies so all higher engine layers can import its utilities.

const Package = pkg.Package(
    name: "oct_base",
    mk: "0.11",
)
