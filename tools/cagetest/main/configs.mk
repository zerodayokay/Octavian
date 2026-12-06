// Why: Defines the cage corruption classes (`K1`..`K7`) and execution configuration catalog for `oct_cagetest`.
// What: `CageClass`, `AllCageClasses`, `ClassName`, `ClassRule`, `ClassDesc`, `ParseCageClass`, `EngineConfigSpec`, `CoreSixTiers`, `AllTier22Configs`, `T2StressAugments`, `FindTier22Config`, `SplitConfigBase`, `ShellConfigEntry`, `ParseShellConfigTable`, and `HasShellConfig`.
// How: Maps each corruption class to its cage invariants and cross-checks shell tier names against `cmd/octavian/shell/shell.mk`.

/// Cage test corruption classes K1..K7.
enum CageClass: u8 {
    K1
    K2
    K3
    K4
    K5
    K6
    K7
}

/// Ordered list of all seven Cage corruption classes K1..K7.
const AllCageClasses: [7]CageClass = [
    CageClass.K1,
    CageClass.K2,
    CageClass.K3,
    CageClass.K4,
    CageClass.K5,
    CageClass.K6,
    CageClass.K7,
]

/// Canonical class identifier (`"K1"`..`"K7"`).
ClassName(c: CageClass): str {
    return match c {
        .K1 { "K1" }
        .K2 { "K2" }
        .K3 { "K3" }
        .K4 { "K4" }
        .K5 { "K5" }
        .K6 { "K6" }
        .K7 { "K7" }
    }
}

/// Cage security rule(s) exercised by `c`.
ClassRule(c: CageClass): str {
    return match c {
        .K1 { "C1" }
        .K2 { "C5" }
        .K3 { "C4, C8" }
        .K4 { "C4, C9, C13" }
        .K5 { "C3, C12" }
        .K6 { "C4, C13" }
        .K7 { "C2" }
    }
}

/// Short description of the corruption target for `c`.
ClassDesc(c: CageClass): str {
    return match c {
        .K1 { "reference words in slots and elements (32-bit cage index bounds)" }
        .K2 { "shape ids in object headers (trusted shape table masking)" }
        .K3 { "element lengths, capacities, and start offsets (wrapping 32-bit offsets)" }
        .K4 { "typed-array byte offsets and backing-store indexes (40-bit data cage mask)" }
        .K5 { "external-table indexes and raw host-pointer tags (type-checked null fallback)" }
        .K6 { "typed-array lengths cached in cells (TA3 backing-store clamped length)" }
        .K7 { "function and code-table indexes (masked power-of-two table bounds)" }
    }
}

/// Parses `"K1"`..`"K7"` (case-insensitive); returns `none` on unknown class (G1).
ParseCageClass(s: str): ?CageClass {
    return match s {
        "K1" | "k1" { some(CageClass.K1) }
        "K2" | "k2" { some(CageClass.K2) }
        "K3" | "k3" { some(CageClass.K3) }
        "K4" | "k4" { some(CageClass.K4) }
        "K5" | "k5" { some(CageClass.K5) }
        "K6" | "k6" { some(CageClass.K6) }
        "K7" | "k7" { some(CageClass.K7) }
        _ { none }
    }
}

/// Specification of one engine configuration row.
struct EngineConfigSpec {
    name: str
    checking_only: bool
    in_t1: bool
    in_t2: bool
}

/// The 6 flagship execution tiers verified in every real in-child `oct_cagetest --self-test` run.
const CoreSixTiers: [6]str = [
    "ray",
    "lockdown",
    "glint-first",
    "helios-o1-forced",
    "helios-o2-forced",
    "default",
]

/// All engine configurations in deterministic order.
const AllTier22Configs: [15]EngineConfigSpec = [
    EngineConfigSpec(name: "default", checking_only: false, in_t1: true, in_t2: true),
    EngineConfigSpec(name: "ray", checking_only: false, in_t1: true, in_t2: true),
    EngineConfigSpec(name: "ray-fallback", checking_only: true, in_t1: true, in_t2: true),
    EngineConfigSpec(name: "lockdown", checking_only: false, in_t1: true, in_t2: true),
    EngineConfigSpec(name: "flags-on", checking_only: false, in_t1: false, in_t2: true),
    EngineConfigSpec(name: "ray-match", checking_only: true, in_t1: false, in_t2: true),
    EngineConfigSpec(name: "ray-t4", checking_only: true, in_t1: false, in_t2: true),
    EngineConfigSpec(name: "ray-t4p", checking_only: true, in_t1: false, in_t2: true),
    EngineConfigSpec(name: "ray-t6", checking_only: true, in_t1: false, in_t2: true),
    EngineConfigSpec(name: "ic-interpret", checking_only: true, in_t1: false, in_t2: true),
    EngineConfigSpec(name: "quicken", checking_only: true, in_t1: false, in_t2: true),
    EngineConfigSpec(name: "glint-first", checking_only: true, in_t1: true, in_t2: true),
    EngineConfigSpec(name: "helios-o1-forced", checking_only: true, in_t1: true, in_t2: true),
    EngineConfigSpec(name: "helios-o2-forced", checking_only: true, in_t1: true, in_t2: true),
    EngineConfigSpec(name: "exits", checking_only: true, in_t1: false, in_t2: true),
]

/// Checking-bin stress modes paired with base configs in T2 to stress GC/evacuation/shapes under K1..K7.
const T2StressAugments: [3]str = [
    "default+gc-every-alloc",
    "default+evacuate-all",
    "ray+shapes",
]

/// Looks up `name` in `AllTier22Configs` (including `<base>+<stress>` combinations).
FindTier22Config(name: str): ?EngineConfigSpec {
    base := SplitConfigBase(name)
    for c in AllTier22Configs {
        if c.name == base {
            return some(c)
        }
    }
    return none
}

/// Returns the base configuration name before any `+` stress modifier.
SplitConfigBase(name: str): str from name {
    bs := name.AsBytes()
    for i in 0..bs.Len() {
        if bs[i] == 43 {
            return name[0..i]
        }
    }
    return name
}

/// Entry extracted from `cmd/octavian/shell/shell.mk`'s `ConfigTable`.
struct ShellConfigEntry {
    name: str
    checking_only: bool
}

/// Parses `ConfigSpec(name: "...", checking_only: true|false)` rows from `cmd/octavian/shell/shell.mk`.
ParseShellConfigTable(a: &Arena, shell_mk: str): OutOfMemory!List[ShellConfigEntry] from a {
    var out := List[ShellConfigEntry].New(a)
    for raw in shell_mk.Lines() {
        line := TrimSpace(raw)
        if !HasPrefix(line, "ConfigSpec(") {
            continue
        }
        name_key := "name: \""
        ni := FindSub(line, name_key, 0)
        if ni < 0 {
            continue
        }
        start := ni + name_key.Len()
        end := FindSub(line, "\"", start)
        if end <= start {
            continue
        }
        cfg_name := try DupStr(a, line[start..end])
        chk_only := ContainsSub(line, "checking_only: true")
        try out.Push(ShellConfigEntry(name: cfg_name, checking_only: chk_only))
    }
    return out
}

/// Returns true when `name` appears in `entries`.
HasShellConfig(entries: []ShellConfigEntry, name: str): bool {
    for e in entries {
        if e.name == name {
            return true
        }
    }
    return false
}
