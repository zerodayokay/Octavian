// Why: Defines the `oct_platform` package boundary for OS, virtual-memory, CPU, fault-handling, and lock-free queue primitives.
// What: Package `oct_platform` depending on `oct_base`, target-selected `native` (`windows`/`linux`/`macos`), `unsafe_modules`, and Windows import libraries.
// How: Selects `windows`, `linux`, or `macos` as the `native` module by target OS and isolates all `unsafe` code to the explicitly listed modules.

const Package = pkg.Package(
    name: "oct_platform",
    deps: [
        pkg.Dep(name: "oct_base", path: "../base"),
    ],
    targets: [
        pkg.Select(os: "windows", modules: [pkg.Module(name: "native", dir: "windows")]),
        pkg.Select(os: "linux", modules: [pkg.Module(name: "native", dir: "linux")]),
        pkg.Select(os: "macos", modules: [pkg.Module(name: "native", dir: "macos")]),
    ],
    unsafe_modules: ["windows", "linux", "macos", "cpu", "vm", "fault", "mpsc"],
    links: [
        pkg.Link(name: "kernelbase.dll", kind: "dynamic", target: "x86_64-windows", path: "windows/kernelbase.def"),
        pkg.Link(name: "advapi32.dll", kind: "dynamic", target: "x86_64-windows", path: "windows/advapi32.def"),
    ],
    mk: "0.11",
)
