// Why: constructor allocation sites need slack tracking to avoid over-allocating inline slots on small objects or resizing immediately on larger ones.
// What: SlackTracker with New, BeginAlloc, RecordObservation, Finish, IsSettled, and FinalInlineCap.
// How: gives the first SlackTrackingAllocCount objects SlackInitialInlineCap inline slots, tracks the peak property count, and settles on a tighter root shape once exhausted.

import cell
import oct_platform.vm
import tuning

/// An allocation site's slack tracking: its first `SlackTrackingAllocCount` objects get a
/// generous `SlackInitialInlineCap` slots; the site then settles on the most properties any of them reached and on the
/// root shape of that capacity (S9). Objects made before the decision keep the pre-decision root shape.
export struct SlackTracker {
    key: RootShapeKey
    pre_root: u32
    post_root: u32
    remaining: u32
    max_props: u8
    settled: bool
}

/// Starts tracking a site whose objects have root key `key` (its inline capacity is the tracker's to choose), and
/// interns the pre-decision root shape.
export SlackTracker.New(ss: &ShapeSpace, agent: ?&AgentShapes, key: RootShapeKey): vm.Error!SlackTracker {
    var pre := key
    pre.inline_cap = tuning.SlackInitialInlineCap
    return SlackTracker(
        key: key,
        pre_root: try ss.GetOrCreateRootShape(agent, pre),
        post_root: 0,
        remaining: tuning.SlackTrackingAllocCount,
        max_props: 0,
        settled: false,
    )
}

/// Returns the root shape, inline capacity and cell size in bytes of the site's next object (O1, O8).
export SlackTracker.BeginAlloc(&self): (root_shape: u32, inline_cap: u8, cell_bytes: u64) {
    cap := if self.settled { self.max_props } else { tuning.SlackInitialInlineCap }
    return (
        root_shape: if self.settled { self.post_root } else { self.pre_root },
        inline_cap: cap,
        cell_bytes: cell.ObjectCellSize(u32(self.key.internal_words), u32(cap)),
    )
}

/// Records the property count one of the first objects reached by its next collection or the end of its constructor,
/// whichever came first, and settles the site after the last of them (O8).
export SlackTracker.RecordObservation(mut self, ss: &ShapeSpace, agent: ?&AgentShapes, prop_count: u16): vm.Error!void {
    if self.settled {
        return
    }
    seen := if prop_count > u16(MaxInlineCap) { MaxInlineCap } else { Trunc[u8](prop_count) }
    if seen > self.max_props {
        self.max_props = seen
    }
    if self.remaining > 0 {
        self.remaining = self.remaining -% 1
    }
    if self.remaining == 0 {
        try self.Finish(ss, agent)
    }
}

/// Settles the site now on the largest count seen and interns that capacity's root shape (O8).
export SlackTracker.Finish(mut self, ss: &ShapeSpace, agent: ?&AgentShapes): vm.Error!void {
    if self.settled {
        return
    }
    var post := self.key
    post.inline_cap = self.max_props
    self.post_root = try ss.GetOrCreateRootShape(agent, post)
    self.settled = true
}

/// Returns true once the site has settled.
export SlackTracker.IsSettled(&self): bool {
    return self.settled
}

/// Returns the settled inline capacity (meaningful once settled).
export SlackTracker.FinalInlineCap(&self): u8 {
    return self.max_props
}
