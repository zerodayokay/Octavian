// Why: Defines the `oct_inspector` package manifest implementing the Chrome DevTools Protocol inspector layer above `octavian`.
// What: `Package` descriptor for `oct_inspector` depending on `octavian` (`../api`), targeting Mk 0.11.
// How: Contains zero `unsafe` modules and decouples inspector protocol handling from shell or transport I/O.

const Package = pkg.Package(
    name: "oct_inspector",
    deps: [
        pkg.Dep(name: "octavian", path: "../api"),
    ],
    mk: "0.11",
)
