// Why: verifies that `VmStack` reservations are registered in the fault claim table and uncommitted-page faults exit cleanly with status 71.
// What: tests for `VmStack` claim-table registration/release and child-process uncommitted-offset trap verification.
// How: spawns a child test process that writes past the committed region inside the 4 MiB masked reservation and asserts status 71.

import oct_platform.fault
import std.proc

const StackCluster: u32 = 31
const StackAgent: u32 = 9

StackClaimContains(hay: []u8, needle: str): bool {
    s := str.From(hay) else {
        return false
    }
    return s.Find(needle).IsSome()
}

test "VM stack reservation is claimed while live, owned through Own, and unclaimed on release" {
    vs := VmStack.New(DefaultVmStackReserveBytes, DefaultVmStackInitCommitBytes).Must()
    base := vs.Base()
    hit := fault.Lookup(base +% DefaultVmStackReserveBytes -% 8).Must()
    Assert(hit.kind == fault.ClaimKind.VmStack && hit.cluster == 0 && hit.agent == fault.NoAgent)
    vs.Own(StackCluster, StackAgent)
    owned := fault.Lookup(base).Must()
    Assert(owned.cluster == StackCluster && owned.agent == StackAgent)
    vs.Release()
    if after := fault.Lookup(base) {
        Assert(after.kind != fault.ClaimKind.VmStack || after.agent != StackAgent)
    }
}

test "SX29: a corrupted VM-stack offset in the uncommitted reservation ends the process with status 71" (sys: &System) {
    if sys.args.Len() > 2 && sys.args[2] == "vm-stack" {
        fault.InstallFilter()
        {
            vs := VmStack.New(DefaultVmStackReserveBytes, DefaultVmStackInitCommitBytes) else {
                proc.Exit(3)
            }
            defer vs.Release()
            vs.Own(StackCluster, StackAgent)
            // Past the committed 64 KiB, inside the 4 MiB reservation: the mask keeps it there.
            v := vs.ReadCell(DefaultVmStackInitCommitBytes +% 8)
            sys.Print("after fault {v}\n", (v)) else {}
            var after := sys.Stdout()
            after.Flush() else {}
        }
        proc.Exit(0)
    }
    out := proc.Run(sys.arena, sys.io, &[sys.args[0], sys.args[1], "vm-stack"], b"", 1 << 20) else {
        Assert(false)
        return
    }
    Assert(out.code == 71)
    Assert(StackClaimContains(out.stderr, "octavian: fault at a claimed address, exit 71: addr="))
    Assert(StackClaimContains(out.stderr, " region=vm-stack cluster=31 agent=9\n"))
    Assert(!StackClaimContains(out.stdout, "after fault"))
}
