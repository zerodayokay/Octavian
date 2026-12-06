// Why: VM stack commit logic and recursion checks depend on page-aligned, positive reserve constants in tuning.
// What: unit test verifying NativeStackReserveBytes, RecursionReserveBytes, VmCommitBlockBytes, VmLimitReserveBytes, and DefaultJsDepthLimit.
// How: checks the 64 KiB native floor, whole-page divisibility against vm.PageBytes, and positive reserve/depth budgets.

import oct_platform.vm

test "exec tuning: the native reserve meets CT1.7's floor, and the VM stack commits whole pages" {
    Assert(Layer() == 1)
    // The native reserve meets at least its 64 KiB floor; a recursive function's reserve is a positive figure.
    Assert(NativeStackReserveBytes >= 64 << 10 && RecursionReserveBytes > 0)
    // The VM stack is committed by block, and VmStack.CommitNextBlock refuses a block that is not whole
    // pages, which would make every frame-push slow path throw.
    Assert(VmCommitBlockBytes > 0 && VmCommitBlockBytes % vm.PageBytes == 0)
    // The room kept above the last frame, and the JS depth budget, are positive figures.
    Assert(VmLimitReserveBytes > 0 && DefaultJsDepthLimit > 0)
}
