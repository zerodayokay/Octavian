// Why: Defines the immutable compilation inputs, feedback profiles, assumption interfaces, and frame descriptors consumed by Helios graph building.
// What: `BuildNoStub`, `BuildMegamorphic`, `BuildNoCell`, `SiteProfile`, `BuildEmptyProfile`, `BuildLedgerBit`, `Assumption`, `ValidityCells`, `CompileInput`, `BuildFrame`, `BuildSiteLedger`, `BuildMark`, `BuildLiveness`, and `BuildLedgerAt`.
// How: Separates graph building from live cluster tables through `SiteProfile`, `ValidityCells`, and `BuildLiveness` interfaces so both live compiles and unit tests supply uniform feedback, ledger masks, and nested inline/OSR frame descriptors.

import helios_ir
import layout
import oct_front.lumen
import oct_front.spectrum.sem

/// The profile word of a site with no IC chain.
export const BuildNoStub: u32 = 0xFFFF_FFFF

/// The call-target count of a site that saw more targets than `SiteProfile.targets` holds.
export const BuildMegamorphic: u8 = 0xFF

/// One site's feedback as the build reads it. Plain data populated from cluster feedback tables
/// with acquire loads or supplied directly in tests.
export struct SiteProfile {
    /// The value types seen (`sem.FbInt32`... `sem.FbAny`); `sem.FbNone` for a site that never ran.
    export types: u32
    /// How many call targets `targets` holds (0 to 4), or `BuildMegamorphic`.
    export ntargets: u8
    /// The call targets' function indexes, the first `ntargets`.
    export targets: [4]u32
    /// The head stub-record index of the site's IC chain, or `BuildNoStub`.
    export ic_head: u32
    /// The ledger word: bit k set when a guard of `CheckKind` k failed at this site.
    export ledger: u32
}

/// A profile of a site that never ran.
export BuildEmptyProfile(): SiteProfile {
    return SiteProfile(types: sem.FbNone, ntargets: 0, targets: [0, 0, 0, 0], ic_head: BuildNoStub, ledger: 0)
}

/// True when the site ran: it saw a type, a call target or an IC stub.
export SiteProfile.Ran(&self): bool {
    return self.types != sem.FbNone || self.ntargets != 0 || self.ic_head != BuildNoStub
}

/// The ledger bit of check kind `kind`.
export BuildLedgerBit(kind: helios_ir.CheckKind): u32 {
    return u32(1) << u32(u8(kind))
}

/// One validity cell an assumption rests on: a cell of the requesting realm's assumption table, or of the
/// cluster's (field feedback, no-subclass and no-debug cells).
export struct Assumption {
    /// True for a cluster cell, false for a realm cell.
    export cluster: bool
    /// The cell's number in its table (`oct_object.protector`'s ids).
    export cell: u32
}

/// No assumption: a speculation that only a guard can make.
export const BuildNoCell: u32 = 0xFFFF_FFFF

/// The validity cells a build reads at compile time to choose an assumption over a guard; the cells
/// a build used are its `deps`, registered at install.
export interface ValidityCells {
    /// True when `cell` holds now.
    Holds(&self, cell: Assumption): bool
}

/// What graph building reads for one code record.
export view struct CompileInput {
    /// The code record: bytecode, A, R, the exception table (trusted, immutable).
    export rec: &lumen.CodeRecord
    /// The site profiles, indexed by feedback slot (`rec.slots`); a slot past the end reads as never run.
    export profiles: []SiteProfile
}

/// The profile of feedback slot `slot`, or an empty one past the table.
export CompileInput.Profile(&self, slot: u32): SiteProfile {
    if int(slot) >= self.profiles.Len() {
        return BuildEmptyProfile()
    }
    return self.profiles[int(slot)]
}

/// The frame one build stands for. The compiled function's is `BuildFrame.Outer()`; an
/// inlined callee's names its code index, the caller's frame state at the call and the call's destination
/// register, and where its returns, its exceptions and TERM go.
export struct BuildFrame {
    /// The code record's index in the compile's table (0 the compiled function, then each inlined callee).
    export code: u32
    /// The caller's frame state when inlined, or `helios_ir.NoFrameState`.
    export parent: helios_ir.FrameStateId
    /// The caller's destination register when inlined, or `helios_ir.NoReg`.
    export pending: u32
    /// Where a `Return` goes: `helios_ir.NoBlock` for a `Return` node, else a `Jump` to this block, whose phi
    /// `ret_phi` takes the value.
    export ret_block: helios_ir.BlockId
    /// The phi of `ret_block` that takes returned values (made by the inliner), or `helios_ir.NoNode`.
    export ret_phi: helios_ir.NodeId
    /// Where an exception with no handler in this frame goes: `helios_ir.NoBlock` for a shared `ReturnSentinel` of
    /// EXC, else this block (an inliner's, which it wires to the caller's handler).
    export exc_block: helios_ir.BlockId
    /// Where TERM goes: `helios_ir.NoBlock` for a shared `ReturnSentinel` of TERM, else this block (the
    /// outermost frame's, since TERM leaves every frame).
    export term_block: helios_ir.BlockId
}

/// The frame of the compiled function itself.
export BuildFrame.Outer(): BuildFrame {
    return BuildFrame(
        code: 0,
        parent: helios_ir.NoFrameState,
        pending: helios_ir.NoReg,
        ret_block: helios_ir.NoBlock,
        ret_phi: helios_ir.NoNode,
        exc_block: helios_ir.NoBlock,
        term_block: helios_ir.NoBlock,
    )
}

/// The ledger bits a build read at one site, recorded in bytecode order per code index.
export struct BuildSiteLedger {
    /// The code index.
    export code: u32
    /// The site's bytecode offset.
    export offset: u32
    /// The ledger word read.
    export bits: u32
}

/// Where one bytecode's nodes begin: every node and block made while lowering the bytecode at
/// (`code`, `pc`) has an id at least `first_node` and `first_block`.
export struct BuildMark {
    /// The code index.
    export code: u32
    /// The bytecode offset.
    export pc: u32
    /// The first node id made for it.
    export first_node: helios_ir.NodeId
    /// The first block id made for it.
    export first_block: helios_ir.BlockId
}

/// Liveness by code index and bytecode offset: a builder answers for its own code index; an
/// inliner answers for every frame it built.
export interface BuildLiveness {
    /// The words of one register bitset of code index `code`, or 0 for a code index it does not know.
    LiveWords(&self, code: u32): int
    /// The registers live before the instruction at (`code`, `pc`) into `out` (`LiveWords(code)` words); false for
    /// a code index it does not know; fails when `pc` starts no instruction.
    LiveBefore(&self, code: u32, pc: u32, out: mut []u64): layout.CompileError!bool
}

/// The ledger bits recorded for (`code`, `offset`) in `ledger` (sorted by code, then offset), or 0. O(log n).
export BuildLedgerAt(ledger: []BuildSiteLedger, code: u32, offset: u32): u32 {
    var lo := 0
    var hi := ledger.Len()
    for lo < hi {
        mid := lo + (hi - lo) / 2
        e := ledger[mid]
        if e.code < code || (e.code == code && e.offset < offset) {
            lo = mid + 1
        } else {
            hi = mid
        }
    }
    if lo < ledger.Len() && ledger[lo].code == code && ledger[lo].offset == offset {
        return ledger[lo].bits
    }
    return 0
}
