// Why: Exercises both partitions of the in-process C ABI conformance suite with `oct_checking` stress hooks active.
// What: Two `test` blocks calling `RunSuitePart(1)` and `RunSuitePart(2)`.
// How: Runs core plus GC stress mode 0 in partition 1 and evacuation stress plus the full C ABI surface in partition 2.

test "K16: abitest.c core + K1/K3/K4b/K10-GC0 runs in process with oct_checking hooks" {
    Assert(RunSuitePart(1) == 0)
}

test "K16/O14: abitest.c K10-EvacuateAll + full 159-export C ABI surface runs in process with oct_checking hooks" {
    Assert(RunSuitePart(2) == 0)
}
