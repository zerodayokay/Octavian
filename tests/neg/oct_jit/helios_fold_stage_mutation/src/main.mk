import oct_jit.rt

/// The retained fold lends the owner until its last use.
export Overlap(a: &Arena, stage: mut rt.StagedNoDebug): int {
    fold := stage.CompileFold(a) else { return 0 }
    _ = stage.Break(0)
    return fold.Native().Bytes().Len()
}
