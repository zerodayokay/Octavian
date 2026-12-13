"""Run the same CLI contracts locally, during PGO training, in CI and before packaging."""

import argparse
from pathlib import Path
import re
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[2]
DIRECTORY = ROOT / "tests" / "smoke"
EXTENSIONS = {".js", ".mjs", ".ts", ".mts", ".jsx", ".tsx"}


def scripts(directory):
    manifest = (directory / "manifest.txt").read_text(encoding="utf-8").splitlines()
    names = [line for line in manifest if line and not line.startswith("#")]
    if not names or len(set(names)) != len(names):
        raise ValueError("empty or duplicate smoke manifest entries")
    actual = {p.name for p in directory.iterdir() if p.is_file() and p.suffix in EXTENSIONS}
    if actual != set(names):
        raise ValueError(f"missing scripts {sorted(set(names) - actual)}, unlisted {sorted(actual - set(names))}")
    return [directory / name for name in names]


def expectations(script):
    fields = {}
    output = []
    for line in script.read_text(encoding="utf-8").splitlines():
        if not line.lstrip().startswith("//"):
            break
        if not re.match(r"^\s*//\s*expect", line):
            continue
        match = re.fullmatch(r"\s*//\s*expect-(exit|stdout|stderr-contains|args):(?: (.*))?", line)
        if not match:
            raise ValueError(f"invalid expectation {line!r}")
        key, value = match[1], match[2] or ""
        if key == "stdout":
            output.append(value + "\n")
        elif not value.strip() or key in fields:
            raise ValueError(f"empty or duplicate expect-{key}")
        else:
            fields[key] = value
    if "exit" not in fields:
        raise ValueError("missing expect-exit")
    return (int(fields["exit"]), "".join(output).encode(), fields.get("stderr-contains"),
            fields.get("args", "").split())


def verify(executable, script, options):
    code, stdout, diagnostic, args = expectations(script)
    # A test can pin its own configuration. An explicit matrix run overrides it.
    if options.config:
        args = [arg for arg in args if not arg.startswith("--config=")]
        args.append(f"--config={options.config}")
    if options.stress:
        args.append(f"--stress={options.stress}")
    command = [str(executable), *args, script.relative_to(ROOT).as_posix()]
    run = subprocess.run(command, cwd=ROOT, stdin=subprocess.DEVNULL, capture_output=True,
                         timeout=options.timeout)
    if run.returncode != code:
        raise ValueError(f"exit {run.returncode}, want {code}, stderr {run.stderr[:400]!r}")
    if run.stdout != stdout:
        at = next((i for i, (a, b) in enumerate(zip(run.stdout, stdout)) if a != b),
                  min(len(run.stdout), len(stdout)))
        raise ValueError(f"stdout byte {at}, got {run.stdout[at:at+120]!r}, want {stdout[at:at+120]!r}")
    if diagnostic is not None and diagnostic.encode() not in run.stderr:
        raise ValueError(f"missing {diagnostic!r} in stderr {run.stderr[:400]!r}")
    if diagnostic is None and run.stderr:
        raise ValueError(f"unexpected stderr {run.stderr[:400]!r}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--config", help="override the configuration specified by each script")
    parser.add_argument("--stress", help="pass a stress configuration to octavian_check")
    parser.add_argument("--timeout", type=int, default=20, help="seconds per process")
    options = parser.parse_args()
    binary = options.binary.resolve()
    if not binary.is_file() or options.timeout < 1:
        parser.error("provide the path to an Octavian executable and a positive timeout")
    try:
        suite = scripts(DIRECTORY)
    except (OSError, ValueError) as error:
        parser.error(str(error))
    failures = 0
    for script in suite:
        try:
            verify(binary, script, options)
        except (OSError, ValueError, subprocess.TimeoutExpired) as error:
            print(f"FAIL {script.name}: {error}", file=sys.stderr, flush=True)
            failures += 1
    print(f"smoke: {len(suite)-failures}/{len(suite)} passed ({failures} failed)")
    return int(failures != 0)


if __name__ == "__main__":
    sys.exit(main())
