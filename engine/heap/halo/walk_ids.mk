// Why: heap snapshot and profiler tools require stable, non-reused node IDs keyed by cage index across moving nursery and evacuation collections.
// What: WalkIdTable and FirstCellNodeId.
// How: assigns odd u64 IDs starting at 3 to avoid colliding with even synthetic root IDs, maintains an open-addressed table while a walk session is attached, prunes swept cells, and remaps live keys through Forwarding hooks before from-space blocks are freed.

import cage
import trusted

// Stable node ID table keyed by cage index while a profiling/snapshot session is attached.
// Ids are positive odd u64s (3, 5, 7, ...) so they never collide with synthetic root node IDs (2, 4, 6, ...) and are
// never reused within a session. Moving collectors (nursery copy and old-space evacuation) update the table via
// rewrite hooks before from-space blocks are freed; dead cells in swept or evacuated blocks are pruned so reused cage
// indexes never inherit a stale ID. Detached tables pay zero allocation and zero rewrite cost.

/// Hash mixer for 32-bit cage indexes.
HashWalkKey(k: u32): u32 {
    x := (k ^ (k >> 16)) *% 0x45D9_F3B
    return x ^ (x >> 16)
}

/// First odd node ID assigned to a heap cell (synthetic root nodes use even IDs).
export const FirstCellNodeId: u64 = 3

/// HW2: Per-agent stable node ID table keyed by cage index, updated by moving collectors (RT1).
export linear view struct WalkIdTable {
    keys: List[u32]
    vals: List[u64]
    used: List[int]
    tmp_keys: List[u32]
    tmp_vals: List[u64]
    live_count: int
    slots_used: int
    attached: bool
    next_id: u64
}

/// Creates a detached `WalkIdTable` backed by `a`, allocating nothing until attached and first assigned.
export WalkIdTable.New(a: &Arena): WalkIdTable from a {
    return WalkIdTable(
        keys: List[u32].New(a),
        vals: List[u64].New(a),
        used: List[int].New(a),
        tmp_keys: List[u32].New(a),
        tmp_vals: List[u64].New(a),
        live_count: 0,
        slots_used: 0,
        attached: false,
        next_id: FirstCellNodeId,
    )
}

/// Attaches a session so node IDs assigned during heap walks are retained and rewritten across collections.
export WalkIdTable.Attach(mut self) {
    self.attached = true
}

/// Detaches the session and clears all tracked cage-index mappings; `next_id` remains monotonic so IDs are never reused.
export WalkIdTable.Detach(mut self) {
    self.ClearEntries()
    self.attached = false
}

/// True when a walk session is attached.
export WalkIdTable.IsAttached(&self): bool {
    return self.attached
}

/// Number of live cell entries currently tracked.
export WalkIdTable.Len(&self): int {
    return self.live_count
}

/// Next node ID that will be assigned to a newly observed cell.
export WalkIdTable.NextId(&self): u64 {
    return self.next_id
}

/// Clears all entries in the hash table while keeping the backing lists reusable.
WalkIdTable.ClearEntries(mut self) {
    ks := self.keys.ItemsMut()
    vs := self.vals.ItemsMut()
    for slot in self.used.Items() {
        ks[slot] = 0
        vs[slot] = 0
    }
    self.used.Clear()
    self.live_count = 0
    self.slots_used = 0
}

/// Grows or compacts the hash table so at least half of all slots remain empty (`key == 0`).
WalkIdTable.EnsureCap(mut self): bool {
    cap := self.keys.Len()
    if cap != 0 && (self.slots_used + 1) * 2 <= cap {
        return true
    }
    new_cap := if cap == 0 {
        64
    } else if self.live_count * 4 <= cap {
        // Tombstones accumulated without net growth: rehash in place without doubling.
        cap
    } else {
        cap * 2
    }
    self.tmp_keys.Clear()
    self.tmp_vals.Clear()
    for slot in self.used.Items() {
        k := self.keys.Items()[slot]
        v := self.vals.Items()[slot]
        if k != 0 && v != 0 {
            self.tmp_keys.Push(k) else {
                self.tmp_keys.Clear()
                self.tmp_vals.Clear()
                return false
            }
            self.tmp_vals.Push(v) else {
                self.tmp_keys.Clear()
                self.tmp_vals.Clear()
                return false
            }
        }
    }
    self.keys.Resize(new_cap, 0) else {
        self.tmp_keys.Clear()
        self.tmp_vals.Clear()
        return false
    }
    self.vals.Resize(new_cap, 0) else {
        self.ClearEntries()
        self.keys.Clear()
        self.vals.Clear()
        self.tmp_keys.Clear()
        self.tmp_vals.Clear()
        return false
    }
    // Pre-reserve `used` and `tmp_*` capacity so subsequent `GetOrAssign`/`Rewrite` stay atomic up to load 0.5.
    self.used.Resize(new_cap, 0) else {
        self.ClearEntries()
        self.keys.Clear()
        self.vals.Clear()
        self.tmp_keys.Clear()
        self.tmp_vals.Clear()
        return false
    }
    self.used.Clear()
    // `tmp_keys` and `tmp_vals` already hold existing pairs; ensure capacity >= new_cap after `InsertTmpPairs`.
    var ks_m := self.keys.ItemsMut()
    var vs_m := self.vals.ItemsMut()
    for i in 0..ks_m.Len() {
        ks_m[i] = 0
        vs_m[i] = 0
    }
    self.live_count = 0
    self.slots_used = 0
    self.InsertTmpPairs(new_cap)
    self.tmp_keys.Resize(new_cap, 0) else {
        self.tmp_keys.Clear()
        self.tmp_vals.Clear()
        return true
    }
    self.tmp_keys.Clear()
    self.tmp_vals.Resize(new_cap, 0) else {
        self.tmp_vals.Clear()
        return true
    }
    self.tmp_vals.Clear()
    return true
}

/// Inserts all `(tmp_keys[i], tmp_vals[i])` pairs into an empty table of power-of-two `cap`.
WalkIdTable.InsertTmpPairs(mut self, cap: int) {
    mask := Trunc[u32](cap - 1)
    nks := self.keys.ItemsMut()
    nvs := self.vals.ItemsMut()
    for i in 0..self.tmp_keys.Len() {
        k := self.tmp_keys.Items()[i]
        v := self.tmp_vals.Items()[i]
        if k == 0 || v == 0 {
            continue
        }
        var s := HashWalkKey(k) & mask
        for nks[Cast[int](s)] != 0 {
            if nks[Cast[int](s)] == k {
                break
            }
            s = (s +% 1) & mask
        }
        si := Cast[int](s)
        if nks[si] == 0 {
            nks[si] = k
            nvs[si] = v
            self.live_count += 1
            self.slots_used += 1
            self.used.Push(si) else {}
        } else {
            if nvs[si] == 0 {
                self.live_count += 1
            }
            nvs[si] = v
        }
    }
    self.tmp_keys.Clear()
    self.tmp_vals.Clear()
}

/// Returns the stable node ID currently assigned to `cage_idx`, or `0` if none.
export WalkIdTable.Get(&self, cage_idx: u32): u64 {
    cap := self.keys.Len()
    if cap == 0 || cage_idx == 0 {
        return 0
    }
    mask := Trunc[u32](cap - 1)
    var s := HashWalkKey(cage_idx) & mask
    ks := self.keys.Items()
    vs := self.vals.Items()
    for _ in 0..cap {
        si := Cast[int](s)
        k := ks[si]
        if k == cage_idx {
            return vs[si]
        }
        if k == 0 {
            return 0
        }
        s = (s +% 1) & mask
    }
    return 0
}

/// Looks up `cage_idx` or assigns and records a fresh monotonic odd node ID if absent.
export WalkIdTable.GetOrAssign(mut self, cage_idx: u32): OutOfMemory!u64 {
    if cage_idx == 0 {
        return 0
    }
    existing := self.Get(cage_idx)
    if existing != 0 {
        return existing
    }
    if !self.EnsureCap() {
        fail OutOfMemory
    }
    cap := self.keys.Len()
    mask := Trunc[u32](cap - 1)
    var s := HashWalkKey(cage_idx) & mask
    ks := self.keys.ItemsMut()
    vs := self.vals.ItemsMut()
    var tombstone: int = -1
    for _ in 0..cap {
        si := Cast[int](s)
        k := ks[si]
        if k == cage_idx {
            if vs[si] == 0 {
                id := self.next_id
                self.next_id = self.next_id +% 2
                vs[si] = id
                self.live_count += 1
            }
            return vs[si]
        }
        if k == 0 {
            dst := if tombstone >= 0 { tombstone } else { si }
            if tombstone < 0 {
                self.used.Push(dst) else {
                    fail OutOfMemory
                }
                self.slots_used += 1
            }
            id := self.next_id
            self.next_id = self.next_id +% 2
            ks[dst] = cage_idx
            vs[dst] = id
            self.live_count += 1
            return id
        }
        if vs[si] == 0 && tombstone < 0 {
            tombstone = si
        }
        s = (s +% 1) & mask
    }
    fail OutOfMemory
}

/// Removes `cage_idx` from the table (keeping its assigned ID retired so it is never reused).
export WalkIdTable.Remove(mut self, cage_idx: u32) {
    cap := self.keys.Len()
    if cap == 0 || cage_idx == 0 || self.live_count == 0 {
        return
    }
    mask := Trunc[u32](cap - 1)
    var s := HashWalkKey(cage_idx) & mask
    ks := self.keys.Items()
    vs := self.vals.ItemsMut()
    for _ in 0..cap {
        si := Cast[int](s)
        k := ks[si]
        if k == cage_idx {
            if vs[si] != 0 {
                vs[si] = 0
                self.live_count -= 1
            }
            return
        }
        if k == 0 {
            return
        }
        s = (s +% 1) & mask
    }
}

/// Removes all entries lying in block `block_idx` (called when a swept block is released).
export WalkIdTable.RemoveBlock(mut self, block_idx: u32) {
    if self.live_count == 0 {
        return
    }
    ks := self.keys.Items()
    vs := self.vals.ItemsMut()
    for slot in self.used.Items() {
        k := ks[slot]
        if k != 0 && vs[slot] != 0 && (k >> 12) == block_idx {
            vs[slot] = 0
            self.live_count -= 1
        }
    }
}

/// Drops entries whose cage index no longer designates a committed live cell start in `bt`
/// (e.g., `PublicGC`-swept cells or freed blocks not yet rewritten through agent sweeps).
export WalkIdTable.PruneDead(mut self, bt: &trusted.BlockTable) {
    if !self.attached || self.live_count == 0 {
        return
    }
    committed := bt.CommittedLen()
    ks := self.keys.Items()
    vs := self.vals.ItemsMut()
    for slot in self.used.Items() {
        k := ks[slot]
        if k == 0 || vs[slot] == 0 {
            continue
        }
        b := k >> 12
        var dead := b >= committed
        if !dead {
            sf := bt.LoadStateFlags(b)
            if !trusted.IsValidBlockState(sf.state) || sf.state == trusted.BlockStateFree {
                dead = true
            } else if sf.state != trusted.BlockStateNursery {
                if !bt.HasStartBit(k) || ((sf.flags & trusted.BlockFlagLarge) != 0 && bt.LoadLargeRun(k) == 0) {
                    dead = true
                }
            }
        }
        if dead {
            vs[slot] = 0
            self.live_count -= 1
        }
    }
}

/// RT1 rewrite hook for nursery collections: resolves every tracked cage index through `fw.Resolve`,
/// updating moved cells in-place via a safe two-pass rebuild and dropping collected cells (resolved to 0).
export WalkIdTable.Rewrite(mut self, fw: &Forwarding) {
    if !self.attached || self.live_count == 0 {
        return
    }
    self.tmp_keys.Clear()
    self.tmp_vals.Clear()
    ks := self.keys.Items()
    vs := self.vals.Items()
    for slot in self.used.Items() {
        k := ks[slot]
        v := vs[slot]
        if k == 0 || v == 0 {
            continue
        }
        nk := fw.Resolve(k)
        if nk != 0 {
            self.tmp_keys.Push(nk) else {
                self.tmp_keys.Clear()
                self.tmp_vals.Clear()
                self.ClearEntries()
                return
            }
            self.tmp_vals.Push(v) else {
                self.tmp_keys.Clear()
                self.tmp_vals.Clear()
                self.ClearEntries()
                return
            }
        }
    }
    self.ClearEntries()
    self.InsertTmpPairs(self.keys.Len())
}

/// RT1 rewrite hook for old-space evacuation slices (`evacuate-all` and OS10): cells inside `from_bits`
/// are moved via their forwarding word if `GcForwarded` is set, or dropped if unmarked/dead in the evacuated block.
export WalkIdTable.RewriteEvacuated(mut self, fw: &Forwarding, from_bits: []u64) {
    if !self.attached || self.live_count == 0 {
        return
    }
    self.tmp_keys.Clear()
    self.tmp_vals.Clear()
    ks := self.keys.Items()
    vs := self.vals.Items()
    for slot in self.used.Items() {
        k := ks[slot]
        v := vs[slot]
        if k == 0 || v == 0 {
            continue
        }
        var nk := k
        if InBits(from_bits, k) {
            gc := fw.bt.CellLoadGc(fw.c, k, cage.CellHeaderBytes)
            if (gc & cage.GcForwarded) != 0 {
                nk = fw.bt.CellLoadShapeId(fw.c, k, cage.CellHeaderBytes)
            } else {
                nk = 0
            }
        } else {
            nk = fw.Resolve(k)
        }
        if nk != 0 {
            self.tmp_keys.Push(nk) else {
                self.tmp_keys.Clear()
                self.tmp_vals.Clear()
                self.ClearEntries()
                return
            }
            self.tmp_vals.Push(v) else {
                self.tmp_keys.Clear()
                self.tmp_vals.Clear()
                self.ClearEntries()
                return
            }
        }
    }
    self.ClearEntries()
    self.InsertTmpPairs(self.keys.Len())
}

/// Releases all arena-backed storage owned by this `WalkIdTable`.
export WalkIdTable.Close(self) {
    WalkIdTable(keys, vals, used, tmp_keys, tmp_vals, live_count, slots_used, attached, next_id) := self
    _ = live_count
    _ = slots_used
    _ = attached
    _ = next_id
    _ = keys.Done()
    _ = vals.Done()
    _ = used.Done()
    _ = tmp_keys.Done()
    _ = tmp_vals.Done()
}
