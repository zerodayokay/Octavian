// Why: Implements the `oct_bench layout` subcommand to inspect fast-path byte spans, taken branches, and out-of-line slow-path calls.
// What: `LayoutUsage` and `LayoutCli`.
// How: Parses `--range`, `--entry`, optional `--head`, `--pdb`, and `--sym` flags, then delegates disassembly and PDB lookup to `count.Layout`.

import count

const LayoutUsage: str = "usage: oct_bench layout <exe> --range <start>..<end> --entry <hex> [--head <hex>] [--pdb <pdb>] [--sym <name>]...\n"

// LayoutCli runs `oct_bench layout`; the exit code.
LayoutCli(sys: &System): int {
    args := sys.args
    a := sys.arena
    var exe := ""
    var pdb := ""
    var range := ""
    var entry := ""
    var head := ""
    var syms := List[str].New(a)
    var i := 2
    for i < args.Len() {
        arg := args[i]
        if arg == "-h" || arg == "--help" {
            sys.Print(LayoutUsage) else {}
            return 0
        }
        if !arg.StartsWith("--") {
            if exe.Len() > 0 {
                sys.PrintErr("oct_bench layout: unexpected argument `{a}`\n", (a: arg)) else {}
                return 2
            }
            exe = arg
            i += 1
            continue
        }
        if i + 1 >= args.Len() {
            sys.PrintErr("oct_bench layout: {a} needs a value\n", (a: arg)) else {}
            return 2
        }
        v := args[i + 1]
        if arg == "--range" {
            range = v
        } else if arg == "--entry" {
            entry = v
        } else if arg == "--head" {
            head = v
        } else if arg == "--pdb" {
            pdb = v
        } else if arg == "--sym" {
            syms.Push(v) else { return 1 }
        } else {
            sys.PrintErr("oct_bench layout: unknown flag `{a}`\n", (a: arg)) else {}
            return 2
        }
        i += 2
    }
    rng := count.ParseHexRange(range) else {
        sys.PrintErr(LayoutUsage) else {}
        return 2
    }
    at := count.ParseHexU64(entry) else {
        sys.PrintErr(LayoutUsage) else {}
        return 2
    }
    var head_at: u64 = 0
    if head.Len() > 0 {
        head_at = count.ParseHexU64(head) else {
            sys.PrintErr(LayoutUsage) else {}
            return 2
        }
    }
    if exe.Len() == 0 {
        sys.PrintErr(LayoutUsage) else {}
        return 2
    }
    if pdb.Len() == 0 {
        pdb = count.DefaultPdbPath(a, exe) else { return 1 }
    }
    got := count.Layout(a, sys, exe, pdb, rng.start, rng.stop, at, head_at, syms.Items()) else { return 1 }
    txt := got else {
        sys.PrintErr("oct_bench layout: llvm tools failed on `{e}`\n", (e: exe)) else {}
        return 1
    }
    sys.Print("{t}", (t: txt)) else {}
    return 0
}
