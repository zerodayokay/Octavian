import octavian

/// Re-exported linear octavian.Global[T] dropped without Release must be rejected with E0402 (L0-28).
export BadDroppedOctGlobal(): u32 {
    var globals := octavian.GlobalTable.New()
    g: octavian.Global[octavian.ObjTag] = globals.Insert[octavian.ObjTag](55) else {
        return 0
    }
    return g.Slot()
}
