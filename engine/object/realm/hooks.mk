// Why: multi-realm GC root scanning, cluster-shared backing stores, and promise rejection callbacks need clean slot and accessor contracts on Realm.
// What: RejectionOpReject, RejectionOpHandle, HostPromiseRejectionFn, PromiseRejectionHooks, NoPromiseRejectionHooks, and Realm methods for promise hooks, shared stores, and peer realm iteration.
// How: stores host callbacks with safe dyn.SharedRef state and exposes indexed accessors over the agent's primary and secondary RealmCore peers.

import exotic
import oct_heap.data
import oct_heap.word
import std.dyn

/// Operation tag for `HostPromiseRejectionFn`: promise rejected with no handler (`ECMA-262 27.5.1.9 "reject"`).
export const RejectionOpReject: u8 = 0

/// Operation tag for `HostPromiseRejectionFn`: handler attached to a previously unhandled rejected promise (`"handle"`).
export const RejectionOpHandle: u8 = 1

/// Host callback invoked by `HostPromiseRejectionTracker` (`ECMA-262 27.5.1.9`).
/// Receives `(host, ctx, realm_id, promise_val, operation)` where `host` carries type-erased safe Mk embedder state
/// (`dyn.SharedRef`) and `operation` is `RejectionOpReject` or `RejectionOpHandle`.
export type HostPromiseRejectionFn = fn(?dyn.SharedRef, u64, u32, word.Value, u8): void

/// Host promise-rejection hook slot declared on `Realm` (`none` by default).
export plain view struct PromiseRejectionHooks {
    /// Type-erased shared host state (`none` for stateless or C ABI hooks).
    export host: ?dyn.SharedRef
    /// Opaque host context word passed alongside `host`.
    export ctx: u64
    /// Host callback invoked on unhandled rejections and late handlers (`none` = no-op).
    export track: ?HostPromiseRejectionFn
}

/// Default empty `PromiseRejectionHooks`.
export const NoPromiseRejectionHooks: PromiseRejectionHooks = PromiseRejectionHooks(host: none, ctx: 0, track: none)

/// Installs the host `PromiseRejectionHooks` slot on this realm (`ECMA-262 27.5.1.9`).
export Realm.SetPromiseRejectionHooks(mut self, hooks: PromiseRejectionHooks into self) {
    self.promise_rejection_hooks = hooks
}

/// Installs or clears the host `HostPromiseRejectionTracker` callback and context word (without `dyn.SharedRef` host).
export Realm.SetPromiseRejectionHook(mut self, track: ?HostPromiseRejectionFn, ctx: u64) {
    self.promise_rejection_hooks = PromiseRejectionHooks(host: none, ctx: ctx, track: track)
}

/// Installs the host `HostPromiseRejectionTracker` callback with safe `dyn.SharedRef` host state.
export Realm.SetPromiseRejectionHookWithHost(mut self, host: ?dyn.SharedRef into self, ctx: u64, track: ?HostPromiseRejectionFn) {
    self.promise_rejection_hooks = PromiseRejectionHooks(host: host, ctx: ctx, track: track)
}

/// Reads this realm's `PromiseRejectionHooks` slot.
export Realm.PromiseRejectionHooks(&self): &PromiseRejectionHooks from self {
    return &self.promise_rejection_hooks
}

/// Invokes the installed `HostPromiseRejectionTracker` callback for the active realm (no-op when unset).
export Realm.NotifyPromiseRejection(&self, promise_val: word.Value, op: u8) {
    if f := self.promise_rejection_hooks.track {
        f(self.promise_rejection_hooks.host, self.promise_rejection_hooks.ctx, self.Active().realm_id, promise_val, op)
    }
}

/// Attaches the cluster-wide shared `&data.Stores` table to this realm.
export Realm.AttachSharedStores(mut self, stores: &data.Stores into self) {
    self.shared_stores = some(stores)
}

/// Consumes `self` and returns it with `stores` attached as a direct field loan (`from self, stores`),
/// never storing `stores` into `self`'s arena.
export Realm.WithSharedStores(self, stores: &data.Stores): Realm from self, stores {
    var out := self
    out.shared_stores = some(stores)
    return out
}

/// Detaches the shared `&data.Stores` table before cluster teardown.
export Realm.DetachSharedStores(mut self) {
    self.shared_stores = none
}

/// Returns the attached shared `&data.Stores` table, if any.
export Realm.SharedStores(&self): ?&data.Stores from self {
    return self.shared_stores
}

/// Total number of realms owned by this agent (`peers[0]` primary + `peers[1..]` secondary).
export Realm.PeerCount(&self): int {
    return self.peers.Len()
}

/// Returns the realm id of owned peer slot `peer_idx` (`0` = primary), or `InvalidRealmId` out of bounds.
export Realm.PeerIdAt(&self, peer_idx: int): u32 {
    items := self.peers.Items()
    if peer_idx < 0 || peer_idx >= items.Len() {
        return InvalidRealmId
    }
    return items[peer_idx].realm_id
}

/// Reads intrinsic `id` of owned peer slot `peer_idx` without switching active realms (`word.Undefined` OOB).
export Realm.PeerIntrinsicAt(&self, peer_idx: int, id: IntrinsicId): word.Value {
    items := self.peers.Items()
    if peer_idx < 0 || peer_idx >= items.Len() {
        return word.Undefined
    }
    return items[peer_idx].rec.Get(IntrinsicWord(u32(id)))
}

/// Collector only: rewrites intrinsic `id` of owned peer slot `peer_idx` after relocation.
export Realm.RewritePeerIntrinsicAt(mut self, peer_idx: int, id: IntrinsicId, val: word.Value) {
    items := self.peers.ItemsMut()
    if peer_idx < 0 || peer_idx >= items.Len() {
        return
    }
    _ = items[peer_idx].rec.Set(IntrinsicWord(u32(id)), val)
}

/// Returns a shared view of the `GlobalObject` of owned peer slot `peer_idx`, or `none` OOB.
export Realm.PeerGlobalObjectAt(&self, peer_idx: int): ?&exotic.GlobalObject from self {
    items := self.peers.Items()
    if peer_idx < 0 || peer_idx >= items.Len() {
        return none
    }
    return some(&items[peer_idx].global_object)
}

/// Collector only: returns a mutable view of the `GlobalObject` of owned peer slot `peer_idx`, or `none` OOB.
export Realm.PeerGlobalObjectMutAt(mut self, peer_idx: int): ?mut exotic.GlobalObject from self {
    items := self.peers.ItemsMut()
    if peer_idx < 0 || peer_idx >= items.Len() {
        return none
    }
    return some(mut items[peer_idx].global_object)
}
