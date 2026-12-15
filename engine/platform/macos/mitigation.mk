// Why: Supplies the macOS target implementation of the JIT process-mitigation lockdown check.
// What: `JitLockdown`.
// How: Returns `false` unconditionally because macOS has no Windows dynamic-code or CFG process mitigation policy.

/// Reports whether process mitigation requires Ray-only lockdown (always false on macOS).
export JitLockdown(): bool {
    return false
}
