// Why: Computes bounded value-dependence key sets linking loop guards to the loads they protect during skeleton LICM.
// What: Internal `LoptKeyCap`, `LoptConstBit`, `LoptKeys`, and key-closure helpers (`Of`, `AddClosure`, `AddOperands`, `Meets`).
// How: Traces guard subjects through pure nodes and load dependences through both pure nodes and object-field reads (stripping `Copy`/`Refine` and canonicalizing constants/params by op+imm) with a 32-key saturation cap so dependences can never be missed.

import helios_ir

// The most values a set names (a target), the size of `LoptKeys.ids`.
const LoptKeyCap: int = 32

// The key bit of a constant: node ids are below 2^32, so a constant's key never names a node.
const LoptConstBit: u64 = 0x8000_0000_0000_0000

// A bounded set of values (see the file comment).
struct LoptKeys {
    n: int
    // True when a value did not fit: the set then meets every set.
    full: bool
    // One bit per key's hash, so two sets whose masks share no bit share no key and need no compare.
    mask: u64
    ids: [LoptKeyCap]u64
}

// The set of the values node `x`'s operands name, through pure nodes, and through reads too when `deep`.
LoptKeys.Of(g: &helios_ir.Graph, x: helios_ir.NodeId, deep: bool): LoptKeys {
    var k := LoptKeys(n: 0, full: false, mask: 0, ids: [0; LoptKeyCap])
    k.AddClosure(g, x, deep)
    return k
}

// Adds the values node `x`'s operands name (see `Of`): a breadth-first walk over the set's own new entries, so each
// value is looked at once. O(cap x operands).
LoptKeys.AddClosure(mut self, g: &helios_ir.Graph, x: helios_ir.NodeId, deep: bool) {
    var i := self.n
    self.AddOperands(g, x)
    for i < self.n && !self.full {
        key := self.ids[i]
        i += 1
        if (key & LoptConstBit) != 0 {
            continue
        }
        y := Trunc[u32](key)
        if LoptKeyExpands(g, y, deep) {
            self.AddOperands(g, y)
        }
    }
}

// True when the walk goes on through node `y`'s operands: a pure node, or a read when `deep`.
LoptKeyExpands(g: &helios_ir.Graph, y: helios_ir.NodeId, deep: bool): bool {
    if helios_ir.Info(g.Op(y)).pure {
        return true
    }
    return deep && g.NodeAt(y).effect == helios_ir.Effect.Read
}

// Adds the key of each of `x`'s operands.
LoptKeys.AddOperands(mut self, g: &helios_ir.Graph, x: helios_ir.NodeId) {
    if x == helios_ir.NoNode || int(x) >= g.NodeCount() || g.IsDead(x) {
        return
    }
    for i in 0..g.InputCount(x) {
        raw := g.Input(x, i)
        if raw == helios_ir.NoNode || int(raw) >= g.NodeCount() || g.IsDead(raw) {
            continue
        }
        y := IvStrip(g, raw)
        if y != helios_ir.NoNode && int(y) < g.NodeCount() && !g.IsDead(y) {
            self.Add(LoptKeyOf(g, y))
        }
    }
}

// The key of value `y`: its id, or, for a node with no operand whose op is pure (a constant, a `Param`), its
// canonicalized value and class under `LoptConstBit`. Integer constants across widths share a key space so cross-width
// guards and loads still relate; tagged cage references share a space with `ConstIndex32` of the same low cage index.
// Two constants may share a key, which only relates more.
LoptKeyOf(g: &helios_ir.Graph, y: helios_ir.NodeId): u64 {
    if g.InputCount(y) != 0 || !helios_ir.Info(g.Op(y)).pure {
        return u64(y)
    }
    op := g.Op(y)
    imm := g.NodeAt(y).imm
    var val := imm
    var tag := u64(u16(op))
    match op {
        .ConstInt32 {
            val = Trunc[u64](i64(Trunc[i32](imm)))
            tag = 0x1_0000
        }
        .ConstUint32 {
            val = u64(Trunc[u32](imm))
            tag = 0x1_0000
        }
        .ConstBit {
            val = imm & 1
            tag = 0x1_0000
        }
        .ConstWord64 {
            tag = 0x1_0000
        }
        .ConstIndex32 {
            val = u64(Trunc[u32](imm))
            tag = 0x2_0000
        }
        .ConstTagged {
            hi := imm >> 48
            if hi >= 0xFFFB && hi <= 0xFFFE {
                val = u64(Trunc[u32](imm))
                tag = 0x2_0000
            }
        }
        _ {}
    }
    v := (val *% 0x9E37_79B9_7F4A_7C15) ^ tag
    return LoptConstBit | (v >> 1)
}

// The mask bit of `key`.
LoptKeyBit(key: u64): u64 {
    return u64(1) << ((key *% 0xC2B2_AE3D_27D4_EB4F) >> 58)
}

// Adds `key` unless the set holds it; a set with no room left becomes full.
LoptKeys.Add(mut self, key: u64) {
    if self.full || self.Has(key) {
        return
    }
    if self.n == LoptKeyCap {
        self.full = true
        return
    }
    self.ids[self.n] = key
    self.n += 1
    self.mask |= LoptKeyBit(key)
}

// True when the set holds `key`.
LoptKeys.Has(&self, key: u64): bool {
    if (self.mask & LoptKeyBit(key)) == 0 {
        return false
    }
    for i in 0..self.n {
        if self.ids[i] == key {
            return true
        }
    }
    return false
}

// True when the two sets share a value, or either is full.
LoptKeys.Meets(&self, other: &LoptKeys): bool {
    if self.full || other.full {
        return true
    }
    if (self.mask & other.mask) == 0 {
        return false
    }
    for i in 0..self.n {
        if other.Has(self.ids[i]) {
            return true
        }
    }
    return false
}
