"""Exercise the source blocks that readers copy from the manual and README."""

import argparse
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
WINDOWS = sys.platform == "win32"
SUFFIX = ".exe" if WINDOWS else ""
BLOCK = re.compile(r"<!-- example: ([^ >\n]+) -->\n\x60{3}[\w-]+\n(.*?)\n\x60{3}", re.S)
PROGRAMS = {
    "receipt.ts": "1425",
    "price.js": "1275",
    "checkout.mjs": '{"currency":"GEL","cents":1425}',
    "verify.mts": "true 300",
    "settings.mjs": "GEL 2",
    "tag.tsx": "<strong>Tea</strong>",
    "multiply.mjs": "1275\n-2",
    "memory.js": "0 42",
    "subtotal.js": "84999575 1275",
    "cart.js": "true 425",
    "counter.js": "0\n3",
}
FILES = set(PROGRAMS) | {"bill.ts", "settings.json", "order.c", "pkg.mk", "main/main.mk"}


def extract(directory):
    written = set()
    for path in [ROOT / "README.md", *sorted((ROOT / "doc").glob("*.md"))]:
        source = path.read_text(encoding="utf-8")
        matches = BLOCK.findall(source)
        if len(matches) != source.count("<!-- example:"):
            raise ValueError(f"Malformed example marker in {path.name}")
        for name, code in matches:
            if name not in FILES or name in written:
                raise ValueError(f"Unexpected or duplicate example {name!r} in {path.name}")
            written.add(name)
            dest = directory / name
            dest.parent.mkdir(exist_ok=True)
            with dest.open("w", encoding="utf-8", newline="\n") as stream:
                stream.write(code + "\n")
    if FILES != written:
        raise ValueError(f"Missing examples: {sorted(FILES - written)}")


def run(directory, args, expected="", *, status=0, stderr=""):
    result = subprocess.run(args, cwd=directory, capture_output=True, text=True,
                            encoding="utf-8", timeout=30)
    signature = (result.returncode, result.stdout.rstrip("\n"), result.stderr.rstrip("\n"))
    if signature != (status, expected, stderr):
        raise RuntimeError(f"{args!s} returned {signature!r}, expected {(status, expected, stderr)!r}")


def shell_examples(directory, shell):
    run(directory, [shell, "-e", "print(6 * 7)"], "42")
    run(directory, [shell, "--module", "-e", "print(typeof this, await Promise.resolve(42))"], "undefined 42")
    for name, output in PROGRAMS.items():
        args = ["425", "3"] if name == "price.js" else []
        run(directory, [shell, name, *args], output)
    run(directory, [shell, "price.js", "425"], status=1, stderr=(
        "Uncaught Error: Give a price in cents and a quantity\n    at <script> (price.js:3:9)"))
    run(directory, [shell, "--module", "-e", "await new Promise(()=>{})"], status=1,
        stderr="octavian: top-level await did not settle in '<eval>'")
    for args, instruction in [(["receipt.ts"], "Mul"), (["--module", "checkout.mjs"], "ModuleBody")]:
        output = subprocess.check_output([shell, "--dump=bytecode", *args], cwd=directory, timeout=10)
        if instruction.encode() not in output:
            raise RuntimeError(f"Missing {instruction} in {args} bytecode")
    print(f"Shell examples passed ({len(PROGRAMS)} files, two expressions, two errors and two bytecode dumps)")


def mk_host(directory, compiler, release):
    out = directory / ("order_host" + SUFFIX)
    flags = ["--release"] if release else []
    subprocess.run([compiler, "build", "-j", "4", *flags, "./" + directory.relative_to(ROOT).as_posix(),
                    "-o", str(out)], cwd=ROOT, check=True, timeout=600)
    run(directory, [out], "1275")
    print("Mk host passed")


def c_host(directory, library, compiler, zig):
    out = directory / ("order" + SUFFIX)
    driver = [compiler, "cc", "-target", "x86_64-windows-gnu"] if zig else [compiler]
    header = library / "octavian.h"
    shutil.copyfile(header if header.exists() else ROOT / "engine/capi/octavian.h", directory / "octavian.h")
    if WINDOWS:
        for file in ("octavianjs.lib", "octavianjs.dll"):
            shutil.copyfile(library / file, directory / file)
        link = ["octavianjs.lib"]
    else:
        so = "liboctavianjs.so.2"
        shutil.copyfile(library / so, directory / so)
        (directory / "liboctavianjs.so").symlink_to(so)
        link = ["-L.", "-loctavianjs", "-Wl,-rpath,$ORIGIN"]
    subprocess.run([*driver, "-std=c11", "-Wall", "-Wextra", "-Werror", "order.c",
                    *link, "-o", str(out)], cwd=directory, check=True, timeout=180)
    run(directory, [out], "1275")
    print("C host passed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("shell", type=Path)
    parser.add_argument("--mk", metavar="COMPILER", help="build and run the Mk host")
    parser.add_argument("--release", action="store_true", help="build the Mk host in release mode")
    parser.add_argument("--debugger", action="store_true", help="run the documented CDP session using Node.js 22+")
    parser.add_argument("--c", action="store_true", help="build and run the C host")
    parser.add_argument("--lib", type=Path, default=ROOT, help="directory with the C library")
    parser.add_argument("--cc", default="clang" if WINDOWS else "cc")
    parser.add_argument("--zig", action="store_true", help="use Zig as the Windows C compiler")
    args = parser.parse_args()
    (ROOT / ".tmp").mkdir(exist_ok=True)
    # The Mk example's relative dependency is two levels below the checkout.
    with tempfile.TemporaryDirectory(prefix="manual-", dir=ROOT / ".tmp") as temp:
        directory = Path(temp)
        extract(directory)
        shell_examples(directory, args.shell.resolve(strict=True))
        if args.debugger:
            subprocess.run(["node", ROOT / "tests/docs/debugger.mjs", args.shell.resolve(strict=True)],
                           cwd=directory, check=True, timeout=210)
        if args.c:
            c_host(directory, args.lib.resolve(strict=True), args.cc, args.zig)
        if args.mk:
            mk_host(directory, args.mk, args.release)


if __name__ == "__main__":
    main()
