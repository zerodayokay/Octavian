// Why: Helios Realm assumption validation needs linear staging owners binding a pending code slot, a Realm NoDebug cell, and cluster entropy.
// What: StagedHeliosRealmDep, ActiveHeliosRealmDep, StageHeliosRealmDep, and StageActiveHeliosRealmDep.
// How: Keeps the issuing CodeTable, active Cx/Env, and Realm loans coherent from blinded fold compilation through ValidatePending or Close cleanup.

import helios_x64
import layout
import oct_base.hash
import oct_exec.runtime
import oct_heap.cx
import oct_heap.trusted
import oct_object.realm
import oct_platform.vm

/// Owns a staged per-function cluster NoDebug cell, an exact pending code slot and an exclusive real Realm loan.
/// Production activation must still prove this Realm belongs to the active cluster/agent and is current in Cx.
export linear view struct StagedHeliosRealmDep {
    target: realm.PendingRealmNoDebug
}

/// Reserves the unpublished Helios slot for the exact verified Ray function and real Realm.
/// The realm's exact byte must already be committed. The stage retains the table and Realm loans until Close.
export StageHeliosRealmDep(a: &Arena, table: mut trusted.CodeTable, r: mut realm.Realm, function: u32,
    image: trusted.ImageRef): vm.Error!StagedHeliosRealmDep from a, table, r {
    target := try r.BindPendingNoDebug(a, mut *table, function, image)
    return StagedHeliosRealmDep(target: target)
}

/// The unpublished code index whose real Realm byte this stage owns.
export StagedHeliosRealmDep.Index(&self): u32 {
    return self.target.Input().Reservation().Index()
}

/// Compiles the original verified Ray function for this exact pending slot. The artifact borrows the stage.
export StagedHeliosRealmDep.CompileFold(&self, a: &Arena): layout.CompileError!helios_x64.HeliosFoldArtifact from a, self {
    return try helios_x64.CompileReservedHeliosFold(a, self.target.Input())
}

/// Registers the staged cluster cell under the issuing code lock and transitions the exact Realm byte.
export StagedHeliosRealmDep.Register(mut self): vm.Error!bool {
    return try self.target.Register()
}

/// Invalidates the registered byte through the same cluster cell and code lock.
export StagedHeliosRealmDep.Break(mut self, epoch: u64): bool {
    return self.target.Break(epoch)
}

/// Invalidates the byte before cancelling the pending code. On unconfirmed invalidation, the index stays reserved.
export StagedHeliosRealmDep.Close(self, epoch: u64): bool {
    StagedHeliosRealmDep(target) := self
    return target.Close(epoch)
}

/// Retains the active agent's exact Cx, Realm and issuing table while its Helios slot is pending.
/// This owner lends compiler artifacts and dependency-write authority during preparation.
export linear view struct ActiveHeliosRealmDep {
    context: mut cx.Cx
    poke: trusted.AgentPoke
    agent: u32
    record: u64
    seed: hash.Secret
    target: realm.PendingRealmNoDebug
}

/// Binds the exact active Env and the issuing table's cluster-owned OS entropy.
export StageActiveHeliosRealmDep(a: &Arena, env: mut runtime.Env, function: u32,
    image: trusted.ImageRef): vm.Error!ActiveHeliosRealmDep from a, env {
    c := env.s.c
    if env.s.agent_cx.cage_base != c.ObjBase() {
        fail vm.RangeError
    }
    seed := env.code.ClusterJitSeed(c) else { fail vm.Unsupported }
    return try BindActiveHeliosRealmDep(a, mut *env.s.agent_cx, env.pk, mut *env.code, mut *env.realm, seed, function, image)
}

// Diagnostic fixtures supply an explicit seed to exercise the exact Env loan without native entropy.
BindDiagnosticHeliosEnv(a: &Arena, env: mut runtime.Env, seed: hash.Secret, function: u32,
    image: trusted.ImageRef): vm.Error!ActiveHeliosRealmDep from a, env {
    return try BindActiveHeliosRealmDep(a, mut *env.s.agent_cx, env.pk, mut *env.code, mut *env.realm, seed, function, image)
}

BindActiveHeliosRealmDep(a: &Arena, context: mut cx.Cx, poke: trusted.AgentPoke,
    table: mut trusted.CodeTable, current: mut realm.Realm, seed: hash.Secret, function: u32,
    image: trusted.ImageRef): vm.Error!ActiveHeliosRealmDep from a, context, poke, table, current {
    agent := current.AgentId()
    if agent == 0 || !poke.Pairs(&*context) || context.agent_id != agent || !runtime.RealmMatches(&*context, &*current) {
        fail vm.RangeError
    }
    record := current.RecordAddr()
    target := try current.BindPendingNoDebug(a, mut *table, function, image)
    return ActiveHeliosRealmDep(context: context, poke: poke, agent: agent, record: record, seed: seed, target: target)
}

ActiveHeliosRealmDep.IsCurrent(&self): bool {
    c := &*self.context
    return self.poke.Pairs(c) && c.agent_id == self.agent && u64(c.realm) == self.record
}

/// Compiles the blinded fold from the active owner and its original reservation.
export ActiveHeliosRealmDep.Compile(&self, a: &Arena): layout.CompileError!helios_x64.HeliosBlindedFoldArtifact from a, self {
    if !self.IsCurrent() {
        fail layout.CompileError.Verify()
    }
    return try helios_x64.CompileReservedBlindedHeliosFold(a, self.target.Input(), self.seed)
}

/// Validates the exact committed byte of the currently paired Realm while its code slot remains pending.
export ActiveHeliosRealmDep.ValidatePending(mut self): vm.Error!bool {
    if !self.IsCurrent() {
        return false
    }
    return try self.target.Register()
}

/// Invalidates the registered byte before canceling the pending slot, even if the Realm is no longer current.
export ActiveHeliosRealmDep.Close(self, epoch: u64): bool {
    ActiveHeliosRealmDep(context: _, poke: _, agent: _, record: _, seed: _, target) := self
    return target.Close(epoch)
}

// Transfers installed NoDebug custody after publication succeeds, ending all Env, Cx, Realm and table loans.
ActiveHeliosRealmDep.IntoInstalled(self, cell: realm.PreparedNoDebugCell): realm.InstalledRealmNoDebug from cell {
    ActiveHeliosRealmDep(context: _, poke: _, agent: _, record: _, seed: _, target) := self
    return target.TakeInstalled(cell)
}
