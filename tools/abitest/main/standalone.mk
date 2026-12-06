// Why: Verifies the shipped `octavianjs.dll` and `octavianjs_static.lib` artifacts with a freestanding C11 host outside the Mk runtime.
// What: `RunStandaloneLibraries` and its toolchain/compile/link helpers (`ResolveToolchain`, `CompileCSource`, `RunStandaloneTarget`).
// How: Locates `clang`, `lld-link`, and the Windows SDK, compiles `abitest.c` and `host_main.c` with `-Wall -Werror -Wextra -ffreestanding`, links each artifact, and executes the resulting binaries.

import std.fs
import std.proc

struct ToolPaths {
    clang: str
    lld_link: str
    sdk_um: str
}

PathExists(io: Io, p: str): bool {
    match fs.Stat(io, p) {
        ok(_) { return true }
        err(_) { return false }
    }
}

ResolveLlvmTool(sys: &System, name: str): ?str from sys, name {
    if d := sys.Env("MK_LLVM") {
        if d.AsBytes().Len() > 0 {
            c1 := sys.arena.Fmt("{d}/{n}.exe", (d: d, n: name)) else { return none }
            if PathExists(sys.io, c1) { return some(c1) }
            c2 := sys.arena.Fmt("{d}/bin/{n}.exe", (d: d, n: name)) else { return none }
            if PathExists(sys.io, c2) { return some(c2) }
        }
    }
    if local := sys.Env("LOCALAPPDATA") {
        if local.AsBytes().Len() > 0 {
            c3 := sys.arena.Fmt("{d}/Programs/LLVM/bin/{n}.exe", (d: local, n: name)) else { return none }
            if PathExists(sys.io, c3) { return some(c3) }
        }
    }
    c4 := sys.arena.Fmt("C:/Program Files/LLVM/bin/{n}.exe", (n: name)) else { return none }
    if PathExists(sys.io, c4) { return some(c4) }
    return some(name)
}

StrGt(a: str, b: str): bool {
    ab := a.AsBytes()
    bb := b.AsBytes()
    n := if ab.Len() < bb.Len() { ab.Len() } else { bb.Len() }
    for i in 0..n {
        if ab[i] != bb[i] {
            return ab[i] > bb[i]
        }
    }
    return ab.Len() > bb.Len()
}

ResolveWinSdkUm(sys: &System): ?str from sys {
    if k := sys.Env("MK_KITS") {
        if k.AsBytes().Len() > 0 {
            k_um := sys.arena.Fmt("{d}/um/x64", (d: k)) else { return none }
            k_lib := sys.arena.Fmt("{d}/kernel32.lib", (d: k_um)) else { return none }
            if PathExists(sys.io, k_lib) { return some(k_um) }
            k_lib2 := sys.arena.Fmt("{d}/kernel32.lib", (d: k)) else { return none }
            if PathExists(sys.io, k_lib2) { return some(k) }
        }
    }
    root := "C:/Program Files (x86)/Windows Kits/10/Lib"
    var dir := fs.Dir.Open(sys.io, root) else { return none }
    defer dir.Close()
    var best_ver := ""
    var best_um := ""
    for {
        ent_opt := dir.Next(sys.arena, sys.io) else { break }
        ent := ent_opt else { break }
        ename := ent.name.Str() else { continue }
        cand_um := sys.arena.Fmt("{r}/{v}/um/x64", (r: root, v: ename)) else { continue }
        cand_lib := sys.arena.Fmt("{u}/kernel32.lib", (u: cand_um)) else { continue }
        if PathExists(sys.io, cand_lib) {
            if best_ver.AsBytes().Len() == 0 || StrGt(ename, best_ver) {
                best_ver = ename
                best_um = cand_um
            }
        }
    }
    if best_um.AsBytes().Len() == 0 {
        return none
    }
    return some(best_um)
}

ResolveToolchain(sys: &System): ?ToolPaths from sys {
    clang := ResolveLlvmTool(sys, "clang") else { return none }
    lld := ResolveLlvmTool(sys, "lld-link") else { return none }
    sdk := ResolveWinSdkUm(sys) else { return none }
    return some(ToolPaths(clang: clang, lld_link: lld, sdk_um: sdk))
}

CompileCSource(sys: &System, clang: str, src: str, obj: str, is_static: bool): bool {
    if is_static {
        args: [13]str = [
            clang,
            "-std=c11",
            "-Wall",
            "-Werror",
            "-Wextra",
            "-DOCT_STATIC",
            "-ffreestanding",
            "-fno-stack-protector",
            "-mno-stack-arg-probe",
            "-O2",
            "-c",
            src,
            obj,
        ]
        var real_args: [14]str = [
            args[0], args[1], args[2], args[3], args[4], args[5], args[6], args[7], args[8], args[9], args[10], args[11], "-o", args[12],
        ]
        out := proc.Run(sys.arena, sys.io, real_args[0..14], "".AsBytes(), 65536) else { return false }
        if out.code != 0 {
            sys.PrintErr("oct_abitest: clang failed on {s}: {e}\n", (s: src, e: str.From(out.stderr) else { "" })) else {}
            return false
        }
        return true
    }
    args: [13]str = [
        clang,
        "-std=c11",
        "-Wall",
        "-Werror",
        "-Wextra",
        "-ffreestanding",
        "-fno-stack-protector",
        "-mno-stack-arg-probe",
        "-O2",
        "-c",
        src,
        "-o",
        obj,
    ]
    out := proc.Run(sys.arena, sys.io, args[0..13], "".AsBytes(), 65536) else { return false }
    if out.code != 0 {
        sys.PrintErr("oct_abitest: clang failed on {s}: {e}\n", (s: src, e: str.From(out.stderr) else { "" })) else {}
        return false
    }
    return true
}

RunExe(sys: &System, label: str, exe_path: str): bool {
    args: [1]str = [exe_path]
    out := proc.Run(sys.arena, sys.io, args[0..1], "".AsBytes(), 65536) else {
        sys.PrintErr("oct_abitest: failed to launch {l}\n", (l: label)) else {}
        return false
    }
    if out.code != 0 {
        sys.PrintErr("oct_abitest: {l} exited {c}: {e}\n", (l: label, c: out.code, e: str.From(out.stderr) else { "" })) else {}
        return false
    }
    return true
}

RunStandaloneTarget(sys: &System, tc: &ToolPaths, scratch: str, is_static: bool): bool {
    tag := if is_static { "static" } else { "dll" }
    abi_obj := sys.arena.Fmt("{d}/abitest_{t}.obj", (d: scratch, t: tag)) else { return false }
    host_obj := sys.arena.Fmt("{d}/host_{t}.obj", (d: scratch, t: tag)) else { return false }
    exe_path := sys.arena.Fmt("{d}/abitest_{t}.exe", (d: scratch, t: tag)) else { return false }
    if !CompileCSource(sys, tc.clang, "tools/abitest/c/abitest.c", abi_obj, is_static) { return false }
    if !CompileCSource(sys, tc.clang, "tools/abitest/c/host_main.c", host_obj, is_static) { return false }
    libpath_flag := sys.arena.Fmt("/libpath:{u}", (u: tc.sdk_um)) else { return false }
    out_flag := sys.arena.Fmt("/out:{p}", (p: exe_path)) else { return false }

    if is_static {
        stat_lib := fs.Absolute(sys.arena, sys.io, "octavianjs_static.lib") else { return false }
        largs: [15]str = [
            tc.lld_link,
            "/nologo",
            "/subsystem:console",
            "/entry:abitest_entry",
            libpath_flag,
            out_flag,
            abi_obj,
            host_obj,
            stat_lib,
            "kernel32.lib",
            "ws2_32.lib",
            "bcrypt.lib",
            "advapi32.lib",
            "ntdll.lib",
            "/incremental:no",
        ]
        lout := proc.Run(sys.arena, sys.io, largs[0..15], "".AsBytes(), 65536) else { return false }
        if lout.code != 0 {
            sys.PrintErr("oct_abitest: lld-link (static) failed: {e}\n", (e: str.From(lout.stderr) else { "" })) else {}
            return false
        }
        return RunExe(sys, "octavianjs_static.lib", exe_path)
    }

    dll_dst := sys.arena.Fmt("{d}/octavianjs.dll", (d: scratch)) else { return false }
    _ = fs.Copy(sys.io, "octavianjs.dll", dll_dst) else { return false }
    imp_lib := fs.Absolute(sys.arena, sys.io, "octavianjs.lib") else { return false }
    largs: [11]str = [
        tc.lld_link,
        "/nologo",
        "/subsystem:console",
        "/entry:abitest_entry",
        libpath_flag,
        out_flag,
        abi_obj,
        host_obj,
        imp_lib,
        "kernel32.lib",
        "/incremental:no",
    ]
    lout := proc.Run(sys.arena, sys.io, largs[0..11], "".AsBytes(), 65536) else { return false }
    if lout.code != 0 {
        sys.PrintErr("oct_abitest: lld-link (dll) failed: {e}\n", (e: str.From(lout.stderr) else { "" })) else {}
        return false
    }
    return RunExe(sys, "octavianjs.dll", exe_path)
}

/// Runs standalone freestanding C11 hosts linked against `octavianjs.dll` and `octavianjs_static.lib`
/// when those built artifacts exist in the working directory.
RunStandaloneLibraries(sys: &System): (ok: bool, ran_dll: bool, ran_static: bool) {
    has_dll := PathExists(sys.io, "octavianjs.dll") && PathExists(sys.io, "octavianjs.lib")
    has_static := PathExists(sys.io, "octavianjs_static.lib")
    if !has_dll && !has_static {
        return (ok: true, ran_dll: false, ran_static: false)
    }
    if !PathExists(sys.io, "tools/abitest/c/abitest.c") || !PathExists(sys.io, "tools/abitest/c/host_main.c") {
        return (ok: true, ran_dll: false, ran_static: false)
    }
    tc := ResolveToolchain(sys) else {
        sys.PrintErr("oct_abitest: LLVM clang/lld-link or Windows SDK not found for standalone DLL/static verification\n") else {}
        return (ok: false, ran_dll: false, ran_static: false)
    }
    tmp_root := fs.TempDir(sys.arena, sys.io) else { return (ok: false, ran_dll: false, ran_static: false) }
    scratch := sys.arena.Fmt("{t}/oct_abitest_standalone", (t: tmp_root)) else {
        return (ok: false, ran_dll: false, ran_static: false)
    }
    fs.RemoveAll(sys.io, scratch) else {}
    fs.MakeDirAll(sys.io, scratch) else { return (ok: false, ran_dll: false, ran_static: false) }
    defer { fs.RemoveAll(sys.io, scratch) else {} }

    var ran_dll := false
    var ran_static := false
    if has_dll {
        if !RunStandaloneTarget(sys, &tc, scratch, false) {
            return (ok: false, ran_dll: false, ran_static: false)
        }
        ran_dll = true
    }
    if has_static {
        if !RunStandaloneTarget(sys, &tc, scratch, true) {
            return (ok: false, ran_dll: ran_dll, ran_static: false)
        }
        ran_static = true
    }
    return (ok: true, ran_dll: ran_dll, ran_static: ran_static)
}
