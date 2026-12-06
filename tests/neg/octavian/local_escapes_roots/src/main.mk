import octavian

/// Re-exported octavian.Local[T] escaping its enclosing octavian.Roots scope must be rejected with E0603 (L0-28).
export BadOctLocalEscapes(): ?octavian.Local[octavian.StrTag] {
    sc := octavian.Roots.New()
    return sc.RootIndex[octavian.StrTag](77)
}
