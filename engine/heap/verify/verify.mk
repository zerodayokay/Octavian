// Why: checking builds need a single entry point combining cell walking, shape invariant/checksum checks, and visibility verification.
// What: `Layer`, `ShapeChecksums` (`New`, `Record`, `Get`, `Release`), `VerifyHeap`, and `VerifyHeapWithPublic`.
// How: records published shape checksums in a `TrustedTable` and runs `walk.Walk`, `CheckShapes`, `CheckVisibility`, and optional publication checks.

import cx
import halo
import oct_platform.vm
import trusted
import walk

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + halo.Layer() + walk.Layer()
}

/// One side-table entry: the checksum recorded at publication, and whether one was (a checksum may be 0).
struct ChecksumEntry {
    sum: u64
    recorded: u64
}

const NoChecksum: ChecksumEntry = ChecksumEntry(sum: 0, recorded: 0)

/// Side table in checking builds: the checksum of each published shape's immutable
/// fields, indexed by shape id. HV1-lite recomputes each live shape's checksum through `VerifyHooks.shape_checksum`
/// and compares; the transitions and the own-key table, written after publication (S14), are outside it.
export linear struct ShapeChecksums {
    table: vm.TrustedTable[ChecksumEntry]
}

/// Reserves a side table for `max_shapes` ids (the shape table's capacity), committing `init_shapes`; both are
/// powers of two.
export ShapeChecksums.New(max_shapes: u32, init_shapes: u32): vm.Error!ShapeChecksums {
    return ShapeChecksums(table: try vm.TrustedTable[ChecksumEntry].New(max_shapes, init_shapes, NoChecksum))
}

/// Records `sum` for `shape_id` at its publication, committing the table up to the id; a republished id (freed and
/// reused, S20) replaces its entry.
export ShapeChecksums.Record(mut self, shape_id: u32, sum: u64): vm.Error!void {
    if shape_id >= self.table.MaxLen() {
        fail vm.RangeError
    }
    for shape_id >= self.table.CommittedLen() {
        _ = try self.table.Grow(NoChecksum)
    }
    _ = self.table.Set(shape_id, ChecksumEntry(sum: sum, recorded: 1))
}

/// Returns the checksum recorded for `shape_id`, or none.
export ShapeChecksums.Get(&self, shape_id: u32): ?u64 {
    if shape_id >= self.table.CommittedLen() {
        return none
    }
    e := self.table.Get(shape_id)
    if e.recorded == 0 {
        return none
    }
    return some(e.sum)
}

/// Releases the table's reservation.
export ShapeChecksums.Release(self) {
    ShapeChecksums(table) := self
    table.Release()
}

/// Full heap verification: `walk.Walk` with `hooks.check_object` on every
/// cell, then, over the live shape table, `hooks.check_shape` (S13) and S1's comparison of each recorded checksum
/// with the one `hooks.shape_checksum` recomputes. Every test that builds cells calls it at its end and asserts the
/// report is clean, and checking builds run it at safepoints. `a` holds
/// the walk's nursery index only.
export VerifyHeap(a: &Arena, v: &walk.HeapView, hooks: &cx.VerifyHooks, sums: &ShapeChecksums): OutOfMemory!walk.Report {
    var report := try walk.Walk(a, v, hooks)
    CheckShapes(v.shapes, hooks, sums, mut report)
    CheckVisibility(v, mut report)
    return report
}

/// Full HV1 verification including visibility rules (`H1`, `H2`, `T15`), publication checksums (`PublicChecksums`),
/// and `H8` mixed-block public-start consistency (`PublicStarts`), run at publication and after collections.
export VerifyHeapWithPublic(
    a: &Arena,
    v: &walk.HeapView,
    hooks: &cx.VerifyHooks,
    sums: &ShapeChecksums,
    pub_sums: ?&PublicChecksums,
    pub_starts: ?&halo.PublicStarts,
): OutOfMemory!walk.Report {
    var report := try walk.Walk(a, v, hooks)
    CheckShapes(v.shapes, hooks, sums, mut report)
    CheckVisibilityMode(v, none, true, mut report)
    if ps := pub_sums {
        CheckPublicChecksums(v, ps, mut report)
    }
    if pst := pub_starts {
        CheckMixedStarts(v, pst, mut report)
    }
    return report
}

/// S13 and S1 over every live shape id: one pass over the shape table's committed ids (01 3.1, S1, S13).
CheckShapes(shapes: &trusted.ShapeTable, hooks: &cx.VerifyHooks, sums: &ShapeChecksums, report: mut walk.Report) {
    n := shapes.CommittedLen()
    var id := trusted.FirstDynamicShapeId
    for id < n {
        if shapes.RefExact(id).IsSome() {
            code := hooks.InvokeCheckShape(id)
            if code != cx.CheckPassed {
                report.Add(walk.Fault.ShapeCheck, id, code)
            }
            if recorded := sums.Get(id) {
                if now := hooks.InvokeShapeChecksum(id) {
                    if now != recorded {
                        report.Add(walk.Fault.Checksum, id, 0)
                    }
                }
            }
        }
        id = id +% 1
    }
}
