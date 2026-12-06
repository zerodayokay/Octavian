// Why: root-scanning tests and verifiers need an exact count and order-independent checksum of every root kind compared against an independent slow walk.
// What: `Census`, `EmptyCensus`, `Census.SameKind`, `CensusInput`, `TakeCensus`, `TakeCensusWithUnswept`, and `SlowSourceCensus`.
// How: runs `halo`'s root scanners with a validating counting visitor and compares source counts/checksums against `SlowSourceCensus`.

import cage
import cx
import halo
import stack
import trusted
import word

/// What one census found, per root kind (`halo.RootKind.Index`): root words, the references among them, and an
/// order-independent checksum of the words; plus the dangling references found and the first one's kind and word.
export struct Census {
    export words: [7]u64
    export refs: [7]u64
    export sums: [7]u64
    export dangling: u32
    export first_bad_kind: int
    export first_bad: word.Value
    /// The barrier's listed remembered cells, counted, not scanned (a scan clears dirty state, BR3).
    export remembered: u32
}

/// A census with nothing counted.
export EmptyCensus(): Census {
    return Census(words: [0; 7], refs: [0; 7], sums: [0; 7], dangling: 0, first_bad_kind: 0, first_bad: 0, remembered: 0)
}

/// True when both censuses saw the same words of kind `k`.
export Census.SameKind(&self, other: &Census, k: halo.RootKind): bool {
    i := k.Index()
    return self.words[i] == other.words[i] && self.refs[i] == other.refs[i] && self.sums[i] == other.sums[i]
}

/// The counting visitor: never rewrites a word.
view struct Counter {
    c: &cage.Cage
    bt: &trusted.BlockTable
    unswept: ?&Map[u32, bool]
    census: Census
}

impl halo.RootWords for Counter {
    Word(mut self, kind: halo.RootKind, w: word.Value): word.Value {
        CountWord(mut self.census, kind, w)
        if word.IsReference(w) && !self.NamesLiveStart(word.RefIndex(w)) {
            if self.census.dangling == 0 {
                self.census.first_bad_kind = kind.Index()
                self.census.first_bad = w
            }
            self.census.dangling = self.census.dangling +% 1
        }
        return w
    }
}

Counter.NamesLiveStart(&self, idx: u32): bool {
    return NamesCellStart(self.c, self.bt, idx) && !halo.IsUnsweptDead(self.bt, self.unswept, idx)
}

/// Adds root word `w` of kind `kind` to the census's counts and checksum.
CountWord(c: mut Census, kind: halo.RootKind, w: word.Value) {
    i := kind.Index()
    c.words[i] = c.words[i] +% 1
    if word.IsReference(w) {
        c.refs[i] = c.refs[i] +% 1
    }
    c.sums[i] = c.sums[i] +% trusted.Mix64(w)
}

/// True when cage index `idx` names a cell start in a live block: a start bit (IM4) outside the nursery; in a nursery
/// block, which keeps none, a header whose shape id is nonzero and not forwarded (a weaker check: the walk's nursery
/// index is `oct_heap.walk`'s).
NamesCellStart(c: &cage.Cage, bt: &trusted.BlockTable, idx: u32): bool {
    b := idx >> 12
    if u64(idx) < (cage.NullRegionSize >> 3) || b >= bt.CommittedLen() {
        return false
    }
    st := bt.LoadState(b)
    if st == trusted.BlockStateFree {
        return false
    }
    if st != trusted.BlockStateNursery {
        return bt.HasStartBit(idx)
    }
    return (bt.CellLoadGc(c, idx, cage.CellHeaderBytes) & cage.GcForwarded) == 0 && bt.CellLoadShapeId(c, idx, cage.CellHeaderBytes) != trusted.InvalidShapeId
}

/// What a census reads of the agent: the cage and block table, its context, VM stack and the code table, its root
/// source and trusted remembered list, and the barrier's listed remembered cells.
export view struct CensusInput[S: halo.RootSource] {
    export c: &cage.Cage
    export bt: &trusted.BlockTable
    export agent_cx: mut cx.Cx
    export vs: mut stack.VmStack
    export code_table: &trusted.CodeTable
    export source: mut S
    export trusted_rem: &halo.TrustedRemembered
    export remembered: u32
}

/// HV1's root census of an agent for a collection of `which` scope: the VM stack and native frames through the one
/// walk, `cx.pending`, the source's words (every word in a full scope; in a nursery scope the trusted remembered list
/// instead of the realm and trusted words), and the barrier's listed remembered cells (RT1). A broken stack is
/// returned as the walk's error.
export TakeCensus[S: halo.RootSource](ci: mut CensusInput[S], which: halo.ScanScope): stack.WalkError!Census {
    return try TakeCensusWithUnswept(mut *ci, which, none)
}

/// Checks roots against live starts, including completed private mark bits where reclamation is pending.
export TakeCensusWithUnswept[S: halo.RootSource](ci: mut CensusInput[S], which: halo.ScanScope, unswept: ?&Map[u32, bool]): stack.WalkError!Census {
    active_unswept: ?&Map[u32, bool] = if u := unswept {
        if u.Len() > 0 { some(u) } else { none }
    } else {
        none
    }
    var counter := Counter(c: ci.c, bt: ci.bt, unswept: active_unswept, census: EmptyCensus())
    _ = try halo.ScanVmStack(&*ci.agent_cx, mut *ci.vs, ci.code_table, mut counter)
    _ = halo.ScanPending(mut *ci.agent_cx, mut counter)
    _ = halo.ScanSource(mut *ci.source, which, mut counter)
    if which == halo.ScanScope.Nursery {
        _ = ci.trusted_rem.Scan(mut *ci.source, mut counter)
    }
    counter.census.remembered = ci.remembered
    return counter.census
}

/// The census's slow oracle for the source: every word of `which` scope read by number, range by range, through no
/// scanner. A census agrees with it, kind by kind, when the source's scanner visited every word once.
export SlowSourceCensus[S: halo.RootSource](s: &S, which: halo.ScanScope): Census {
    var out := EmptyCensus()
    nr := s.RangeCount()
    var r: u32 = 0
    for r < nr {
        k := s.RangeKind(r)
        if k.InScope(which) {
            len := s.RangeLen(r)
            var i: u32 = 0
            for i < len && i <= halo.RootIndexMask {
                CountWord(mut out, k, s.LoadRoot(halo.RootNumber(r, i)))
                i = i +% 1
            }
        }
        r = r +% 1
    }
    return out
}
