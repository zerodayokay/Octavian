// Why: Runs `oct_helios_rules --check` during T1 CI to verify the Helios IR rules matcher is up to date.
// What: `RunHeliosRulesCheck`.
// How: Invokes the freshly built `oct_helios_rules.exe --check --root <abs_root>` binary from the dev build directory via `RunStep`.

/// Runs `oct_helios_rules --check` from the dev build in `dev_dir` over the tree at `abs_root`.
RunHeliosRulesCheck(sys: &System, dev_dir: str, abs_root: str): OutOfMemory!bool {
    exe := try JoinPath(sys.arena, dev_dir, "oct_helios_rules.exe")
    argv := [exe, "--check", "--root", abs_root]
    return try RunStep(sys, "oct_helios_rules --check (12 6.4 matcher up to date, J31)", argv[..])
}
