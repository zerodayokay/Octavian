import octavian

/// Linear octavian.Agent dropped without Close must be rejected with E0402 (06-embedding.md section 2, L0-28).
export BadDroppedOctAgent(c: mut octavian.Cluster): u32 {
    ag := c.NewAgent()
    return ag.Slot()
}
