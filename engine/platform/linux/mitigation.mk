// Why: Supplies the Linux target implementation of the JIT process-mitigation lockdown check.
// What: `JitLockdown`.
// How: Returns `false` unconditionally because Linux has no Windows dynamic-code or CFG process mitigation policy.

/// Reports whether process mitigation requires Ray-only lockdown (always false on Linux).
export JitLockdown(): bool {
    return false
}
