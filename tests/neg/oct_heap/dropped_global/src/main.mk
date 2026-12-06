import oct_heap.roots

/// Linear Global[T] dropped without Release must be rejected with E0402 (Ruling 1, L0-07).
export BadDroppedGlobal(): u32 {
    var globals := roots.GlobalTable.New()
    g := globals.Insert[roots.ObjTag](55) else {
        return 0
    }
    return g.Slot()
}
