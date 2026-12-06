import oct_heap.roots

/// Local[T] escaping its enclosing Roots scope must be rejected with E0603 (Ruling 1, L0-07).
export BadLocalEscapes(): ?roots.Local[roots.StrTag] {
    sc := roots.Roots.New()
    return sc.RootIndex[roots.StrTag](99)
}
