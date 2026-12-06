// Why: built-in fast paths need O(1) watching of prototype and constructor mutations without scanning every shape.
// What: IsProtectorIntact, BreakProtector, and ProtectorRegistry (New, RegisterWatchedKey, RegisterWatchedProperty, RegisterIndexedTarget, IsWatchedKey, OnDefineProperty, OnDefineIndexedProperty, Release).
// How: tracks watched property keys and target objects in flat watch lists, short-circuiting non-watched keys via an open-addressed key set and breaking the associated protector cell once on mutation.

import oct_platform.vm

/// Returns true iff VC6 protector `protector_id` still holds in `assumptions`.
export IsProtectorIntact(assumptions: &AssumptionTable, protector_id: u32): bool {
    return protector_id < ProtectorCount && assumptions.IsValid(protector_id)
}

/// Breaks VC6 protector `protector_id` in `assumptions`' realm, once and for good (VC1, VC6).
export BreakProtector(protector_id: u32, assumptions: mut AssumptionTable, deps: &DepTable, current_epoch: u64): bool {
    return protector_id < ProtectorCount && assumptions.InvalidateCell(protector_id, deps, current_epoch)
}

/// What one protector watches (VC6): a key on any object (`target == 0`, the watched-key list, S11), a descriptor
/// `(target, key)`, or the indexed adds to `target` (`indexed`).
struct WatchRule {
    protector_id: u32
    key: u32
    target: u64
    indexed: bool
}

const EmptyWatchRule: WatchRule = WatchRule(protector_id: 0, key: 0, target: 0, indexed: false)
const MaxWatchRules: u32 = 4096
const InitWatchRules: u32 = 16

/// A realm's VC6 watch registry: which define breaks which protector. A protector breaks only when its own fact
/// fails: a define of its watched key on any object, of its watched descriptor on its own target, or an indexed add to
/// its own target. A `has-watched` flag or a watched attribute only routes a store to the runtime path (S11, VC6).
export linear struct ProtectorRegistry {
    rules: vm.TrustedTable[WatchRule]
    len: u32
}

/// Creates an empty registry backed by `vm.TrustedTable` (`_ = a`; zero arena borrow).
export ProtectorRegistry.New(a: &Arena): vm.Error!ProtectorRegistry {
    _ = a
    rules := try vm.TrustedTable[WatchRule].New(MaxWatchRules, InitWatchRules, EmptyWatchRule)
    return ProtectorRegistry(rules: rules, len: 0)
}

ProtectorRegistry.Add(mut self, rule: WatchRule): OutOfMemory!bool {
    if rule.protector_id >= ProtectorCount {
        return false
    }
    var i: u32 = 0
    for i < self.len {
        r := self.rules.Get(i)
        if r.protector_id == rule.protector_id && r.key == rule.key && r.target == rule.target && r.indexed == rule.indexed {
            return true
        }
        i = i +% 1
    }
    for self.len >= self.rules.CommittedLen() {
        _ = self.rules.Grow(EmptyWatchRule) else {
            fail OutOfMemory
        }
    }
    _ = self.rules.Set(self.len, rule)
    self.len = self.len +% 1
    return true
}

/// Puts `key` on the watched-key list for `protector_id`: a define of it on any object breaks the protector (S11).
export ProtectorRegistry.RegisterWatchedKey(mut self, key: u32, protector_id: u32): OutOfMemory!bool {
    return try self.Add(WatchRule(protector_id: protector_id, key: key, target: 0, indexed: false))
}

/// Watches descriptor `key` of object `target_id` for `protector_id` (VC6).
export ProtectorRegistry.RegisterWatchedProperty(mut self, target_id: u64, key: u32, protector_id: u32): OutOfMemory!bool {
    if target_id == 0 {
        return false
    }
    return try self.Add(WatchRule(protector_id: protector_id, key: key, target: target_id, indexed: false))
}

/// Watches the indexed adds to `target_id` (`Array.prototype`, `Object.prototype`) for `protector_id` (VC6 no-elements).
export ProtectorRegistry.RegisterIndexedTarget(mut self, target_id: u64, protector_id: u32): OutOfMemory!bool {
    if target_id == 0 {
        return false
    }
    return try self.Add(WatchRule(protector_id: protector_id, key: 0, target: target_id, indexed: true))
}

/// Returns true iff `key` is on the watched-key list, so its add-property transitions are flagged watched (S11).
export ProtectorRegistry.IsWatchedKey(&self, key: u32): bool {
    var i: u32 = 0
    for i < self.len {
        r := self.rules.Get(i)
        if r.target == 0 && !r.indexed && r.key == key {
            return true
        }
        i = i +% 1
    }
    return false
}

/// The runtime path of a define of `key` on `target_id` (VC6): breaks each protector watching that key on any object
/// or that descriptor of `target_id`. Returns the mask `1 << id` of the protectors this call broke.
export ProtectorRegistry.OnDefineProperty(
    &self,
    target_id: u64,
    key: u32,
    assumptions: mut AssumptionTable,
    deps: &DepTable,
    current_epoch: u64,
): u32 {
    var broken: u32 = 0
    var i: u32 = 0
    for i < self.len {
        r := self.rules.Get(i)
        if !r.indexed && r.key == key && (r.target == 0 || r.target == target_id) {
            if BreakProtector(r.protector_id, assumptions, deps, current_epoch) {
                broken = broken | (u32(1) << r.protector_id)
            }
        }
        i = i +% 1
    }
    return broken
}

/// The runtime path of an indexed add to `target_id` (VC6 no-elements): breaks each protector watching its indexed
/// adds. Returns the mask of the protectors this call broke.
export ProtectorRegistry.OnDefineIndexedProperty(
    &self,
    target_id: u64,
    assumptions: mut AssumptionTable,
    deps: &DepTable,
    current_epoch: u64,
): u32 {
    var broken: u32 = 0
    var i: u32 = 0
    for i < self.len {
        r := self.rules.Get(i)
        if r.indexed && r.target == target_id {
            if BreakProtector(r.protector_id, assumptions, deps, current_epoch) {
                broken = broken | (u32(1) << r.protector_id)
            }
        }
        i = i +% 1
    }
    return broken
}

/// Consumes the registry and releases its trusted table.
export ProtectorRegistry.Release(self) {
    ProtectorRegistry(rules, len: _) := self
    rules.Release()
}
