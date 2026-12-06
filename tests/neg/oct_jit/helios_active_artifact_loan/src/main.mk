import oct_jit.rt

/// Retaining a compiled artifact keeps the owner's mutable validation path borrowed.
export ValidateWhileBorrowed(a: &Arena, owner: mut rt.ActiveHeliosRealmDep): int {
    artifact := owner.Compile(a) else { return 0 }
    _ = owner.ValidatePending() else { false }
    return artifact.Fold().Native().Bytes().Len()
}
