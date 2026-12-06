// Why: Entry point for `oct_abitest`, running the C ABI conformance suite in process with checking hooks and against standalone shared/static libraries.
// What: `RunSuitePart`, `RunSuite`, and `Main`.
// How: Wires `oct_checking.stress` hooks into `cdrive`, runs `abitest.c` on foreign OS threads, reports failing C source lines, and optionally invokes `RunStandaloneLibraries`.

import cdrive
import oct_capi.capi
import oct_checking.stress
import std.proc

/// Wires checking hooks/stress bits and runs partition `part` (`0` = all, `1` = core + GC stress 0, `2` = GC stress 1 + full C ABI surface) in-process.
export RunSuitePart(part: i32): i32 {
    _ = capi.AbiVersion
    cdrive.SetCheckingConfig(
        Cast[u64](stress.CoarseChecksSlot),
        u64(stress.StressGcEveryAlloc | stress.StressVerifyHeap),
        u64(stress.StressGcEveryAlloc | stress.StressEvacuateAll | stress.StressVerifyHeap),
    )
    return cdrive.RunPart(part)
}

/// Wires checking hooks/stress bits and runs `abitest.c` in-process, exiting 1 when any check fails.
export RunSuite(): i32 {
    return RunSuitePart(0)
}

/// Runs abitest.c's cases in-process (with oct_checking stress) AND against built octavianjs.dll + octavianjs_static.lib.
export Main(sys: &System) {
    var in_process_only := false
    for i in 1..sys.args.Len() {
        if sys.args[i] == "--in-process-only" {
            in_process_only = true
        }
    }
    failed := RunSuite()
    if failed != 0 {
        sys.PrintErr("oct_abitest: {n} check(s) failed\n", (n: failed)) else {}
        var idx := 0
        for idx < 128 {
            line := cdrive.FailLine(Trunc[i32](idx))
            if line == 0 {
                break
            }
            sys.PrintErr("  failed at abitest.c:{l}\n", (l: line)) else {}
            idx = idx + 1
        }
        proc.Exit(1)
    }
    if !in_process_only {
        res := RunStandaloneLibraries(sys)
        if !res.ok {
            proc.Exit(1)
        }
        if res.ran_dll && res.ran_static {
            sys.Print("oct_abitest: ok (in-process + octavianjs.dll + octavianjs_static.lib)\n", ()) else {}
            return
        }
    }
    sys.Print("oct_abitest: ok\n", ()) else {}
}
