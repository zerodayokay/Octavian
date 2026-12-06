// Why: Provides the CLI entry point for `oct_header` to generate or verify `engine/capi/octavian.h`.
// What: `ParseCli` and `Main`, dispatching `generate` and `check` modes.
// How: Parses CLI flags (`--api`, `--out`, `--mk-header`, `--clang`), then either emits `octavian.h` from `api*.mk` or runs `CheckHeaders` with `clang`.

import std.fs
import std.proc

ParseCli(args: []str): BadArgs!CliOpts from args {
    var opts := CliOpts(
        mode: "generate",
        api_path: "engine/capi/capi/api.mk",
        out_path: "engine/capi/octavian.h",
        mk_header_path: "octavianjs.h",
        clang_path: "",
        show_help: false,
    )
    var i := 1
    for i < args.Len() {
        arg := args[i]
        if arg == "generate" || arg == "check" {
            opts.mode = arg
            i = i + 1
            continue
        }
        if arg == "--check" {
            opts.mode = "check"
            i = i + 1
            continue
        }
        if arg == "-h" || arg == "--help" {
            opts.show_help = true
            i = i + 1
            continue
        }
        if arg == "--api" && i + 1 < args.Len() {
            opts.api_path = args[i + 1]
            i = i + 2
            continue
        }
        if arg == "--out" && i + 1 < args.Len() {
            opts.out_path = args[i + 1]
            i = i + 2
            continue
        }
        if arg == "--mk-header" && i + 1 < args.Len() {
            opts.mk_header_path = args[i + 1]
            i = i + 2
            continue
        }
        if arg == "--clang" && i + 1 < args.Len() {
            opts.clang_path = args[i + 1]
            i = i + 2
            continue
        }
        fail BadArgs
    }
    return opts
}

/// Generates or verifies `engine/capi/octavian.h` from `engine/capi/capi/api*.mk`.
export Main(sys: &System) {
    opts := ParseCli(sys.args) else {
        sys.PrintErr("usage: oct_header [generate|check] [--api PATH] [--out PATH] [--mk-header PATH] [--clang PATH]\n") else {}
        proc.Exit(2)
    }
    if opts.show_help {
        sys.Print("usage: oct_header [generate|check] [--api PATH] [--out PATH] [--mk-header PATH] [--clang PATH]\n") else {}
        return
    }

    if opts.mode == "check" {
        clang := ResolveClang(sys, opts.clang_path) else e {
            match e {
                ClangNotFound {
                    sys.PrintErr("oct_header: clang not found (set MK_LLVM, add clang to PATH, or pass --clang)\n") else {}
                }
                _ {
                    sys.PrintErr("oct_header: out of memory resolving clang\n") else {}
                }
            }
            proc.Exit(1)
        }
        CheckHeaders(sys.arena, sys.io, opts.api_path, opts.out_path, opts.mk_header_path, clang) else e {
            match e {
                HeaderStale {
                    sys.PrintErr("oct_header: engine/capi/octavian.h is out of date; run oct_header generate\n") else {}
                }
                _ {
                    sys.PrintErr("oct_header: header check failed\n") else {}
                }
            }
            proc.Exit(1)
        }
        return
    }

    api_src := ReadApiSources(sys.arena, sys.io, opts.api_path) else {
        sys.PrintErr("oct_header: failed to read api.mk\n") else {}
        proc.Exit(1)
    }
    var has_start := false
    match fs.ReadText(sys.arena, sys.io, opts.mk_header_path) {
        ok(mk_hdr) { has_start = HasMkStartDecl(mk_hdr) }
        err(_) {}
    }
    model := ParseApiMk(sys.arena, api_src) else {
        sys.PrintErr("oct_header: failed to parse api.mk\n") else {}
        proc.Exit(1)
    }
    out_text := GenerateOctavianH(sys.arena, &model, has_start) else {
        sys.PrintErr("oct_header: out of memory\n") else {}
        proc.Exit(1)
    }
    fs.WriteAll(sys.io, opts.out_path, out_text.AsBytes()) else {
        sys.PrintErr("oct_header: failed to write octavian.h\n") else {}
        proc.Exit(1)
    }
}
