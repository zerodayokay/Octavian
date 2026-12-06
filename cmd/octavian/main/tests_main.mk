// Why: Confirms the shipping `octavian` binary configuration rejects checking-only flags and disables checking slots.
// What: One `test` block verifying `ShippingConfig()` fields and exit status `2` on `--crash-test` arguments.
// How: Executes `shell.ExecuteWithArgs` with `ShippingConfig()` and asserts usage error codes.

import shell

test "octavian shipping bin config disables checking flags and checks slot" (sys: &System) {
    Assert(Layer() > 0)
    cfg := shell.ShippingConfig()
    Assert(!cfg.allow_checking_flags)
    Assert(cfg.checks_slot == 0)
    Assert(cfg.check_sentinel.Len() == 0)

    st_panic := shell.ExecuteWithArgs(sys, cfg, ["--crash-test=panic"][..])
    Assert(st_panic.Code() == 2)
    st_exit70 := shell.ExecuteWithArgs(sys, cfg, ["--crash-test=exit70"][..])
    Assert(st_exit70.Code() == 2)
}
