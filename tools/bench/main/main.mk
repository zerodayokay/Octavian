// Why: Provides the CLI entry point for `oct_bench`, dispatching static instruction counting (`count`, `layout`) and benchmark harness (`run`, `compare`, `counts`, `publish`, `b9`, `corpus`) subcommands.
// What: `Main`, routing CLI subcommands and running `count.CountFunction` / `count.CountRange`.
// How: Handles `--fn` and `--range` disassembly counting directly, forwards `layout` to `LayoutCli`, and delegates all harness subcommands to `Cli`.

import count
import std.proc

/// Main dispatches `oct_bench` subcommands.
export Main(sys: &System) {
    args := sys.args
    if args.Len() < 2 || args[1] == "-h" || args[1] == "--help" {
        sys.Print("usage: oct_bench count <exe> [--pdb <pdb>] (--fn <symbol> | --range <start>..<end>)\n{u}", (u: CliUsage)) else {}
        return
    }
    if args[1] == "layout" {
        proc.Exit(LayoutCli(sys))
    }
    if args[1] != "count" {
        // The harness: run, compare, publish.
        proc.Exit(Cli(sys))
    }

    var exe_path := ""
    var pdb_path := ""
    var fn_name := ""
    var range_str := ""
    var i := 2
    for i < args.Len() {
        arg := args[i]
        if arg == "--pdb" {
            if i + 1 >= args.Len() {
                sys.PrintErr("oct_bench count: --pdb requires a path\n") else {}
                proc.Exit(2)
            }
            pdb_path = args[i + 1]
            i += 2
        } else if arg == "--fn" {
            if i + 1 >= args.Len() {
                sys.PrintErr("oct_bench count: --fn requires a symbol\n") else {}
                proc.Exit(2)
            }
            fn_name = args[i + 1]
            i += 2
        } else if arg == "--range" {
            if i + 1 >= args.Len() {
                sys.PrintErr("oct_bench count: --range requires <start>..<end>\n") else {}
                proc.Exit(2)
            }
            range_str = args[i + 1]
            i += 2
        } else if arg == "-h" || arg == "--help" {
            sys.Print("usage: oct_bench count <exe> [--pdb <pdb>] (--fn <symbol> | --range <start>..<end>)\n") else {}
            return
        } else if exe_path.Len() == 0 {
            exe_path = arg
            i += 1
        } else {
            sys.PrintErr("oct_bench count: unexpected argument `{arg}`\n", (arg: arg)) else {}
            proc.Exit(2)
        }
    }

    if exe_path.Len() == 0 || (fn_name.Len() == 0 && range_str.Len() == 0) || (fn_name.Len() > 0 && range_str.Len() > 0) {
        sys.PrintErr("oct_bench count: provide <exe> and exactly one of --fn <symbol> or --range <start>..<end>\n") else {}
        proc.Exit(2)
    }

    if range_str.Len() > 0 {
        rng := count.ParseHexRange(range_str) else {
            sys.PrintErr("oct_bench count: invalid --range `{r}`\n", (r: range_str)) else {}
            proc.Exit(2)
        }
        rep_opt := count.CountRange(sys.arena, sys, exe_path, range_str, rng.start, rng.stop) else {
            sys.PrintErr("oct_bench count: out of memory\n") else {}
            proc.Exit(1)
        }
        rep := rep_opt else {
            sys.PrintErr("oct_bench count: failed to disassemble range `{r}`\n", (r: range_str)) else {}
            proc.Exit(1)
        }
        txt := count.FormatReport(sys.arena, &rep) else {
            proc.Exit(1)
        }
        sys.Print("{t}", (t: txt)) else {}
        return
    }

    if pdb_path.Len() == 0 {
        pdb_path = count.DefaultPdbPath(sys.arena, exe_path) else {
            proc.Exit(1)
        }
    }
    rep_opt := count.CountFunction(sys.arena, sys, exe_path, pdb_path, fn_name) else {
        sys.PrintErr("oct_bench count: out of memory\n") else {}
        proc.Exit(1)
    }
    rep := rep_opt else {
        sys.PrintErr("oct_bench count: symbol `{f}` not found or llvm tools failed\n", (f: fn_name)) else {}
        proc.Exit(1)
    }
    txt := count.FormatReport(sys.arena, &rep) else {
        proc.Exit(1)
    }
    sys.Print("{t}", (t: txt)) else {}
}
