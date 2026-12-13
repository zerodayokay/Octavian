"""Compare identical programs under Octavian and standalone V8 on an idle Windows host."""

import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import corpus
from idle import Quiet, process_ticks
from paired import FIXTURES, collect, peak_working_set

# Fixed work counts in both shells. No independent calibration or shell-specific timer.
BATCHES = {
    "call": 768, "property": 768, "json": 131072, "map": 4096, "regexp": 262144,
    "pack": 8192, "wasm-call": 8192, "wasm-loop": 6144, "acorn": 4096,
}
WARM_UP, TIMED = 4, 5
# Keep queue depth sensitivity separate from the default peer comparison.
WINDOWS = {f"window-{n}": n for n in (1, 8, 64, 512, 4096, 16384, 30000)}
COLD = tuple(sorted(list(corpus.PROGRAMS) +
                    [name for name in FIXTURES if name != "dynamic-literals"] +
                    ["l1/" + f.stem for f in (HERE / "l1").glob("*.js")]))


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def program(name, folder, root):
    if name in WINDOWS:
        script = (HERE / "stream-window.js").read_text(encoding="utf-8")
        setting = "const windowSize = 8;"
        if script.count(setting) != 1:
            raise ValueError("expected one stream window setting")
        path = folder / (name + ".js")
        path.write_bytes(script.replace(setting, f"const windowSize = {WINDOWS[name]};").encode())
        return path
    if name in corpus.PROGRAMS:
        return corpus.program(root, folder, name)
    if name not in BATCHES:
        return HERE / (name + ".js")
    warm = HERE / "warm"
    text = f"var batchCount={WARM_UP + TIMED},batchSize={BATCHES[name]};\n"
    if name == "acorn":
        text += corpus.source(root, name) + "\n;var warmAcorn = acorn;\n"
    text += (warm / (name + ".js")).read_text(encoding="utf-8")
    text += (warm / "window.js").read_text(encoding="utf-8")
    path = folder / (name + ".js")
    path.write_bytes(text.encode())
    return path


def result(output, warm):
    if not warm:
        # d8's print writes CRLF on Windows. Keep all other bytes including final LF.
        return output.replace(b"\r\n", b"\n").decode("utf-8"), None
    row = json.loads(output)
    if not isinstance(row, dict) or set(row) != {"checks", "timings"}:
        raise ValueError(row)
    checks, times = row["checks"], row["timings"]
    if (not isinstance(checks, list) or not isinstance(times, list) or
            len(checks) != WARM_UP + TIMED or len(times) != len(checks) or
            not all(type(x) is int for x in checks + times) or min(times) < 0 or
            sum(times[WARM_UP:]) == 0):
        raise ValueError(row)
    return checks, times


def run(executable, script, warm):
    start = time.perf_counter_ns()
    with subprocess.Popen([executable, script], stdin=subprocess.DEVNULL,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE) as child:
        try:
            stdout, stderr = child.communicate(timeout=180)
        except subprocess.TimeoutExpired:
            child.kill()
            child.wait()
            raise
        wall = (time.perf_counter_ns() - start) / 1_000_000
        if child.returncode or stderr or not stdout:
            raise RuntimeError((executable, script.name, child.returncode, stdout[:320], stderr[:320]))
        ticks = process_ticks(child)
        sample = dict(wall_ms=wall, peak_bytes=peak_working_set(child), cpu_ticks=ticks)
    signature, times = result(stdout, warm)
    if times is not None:
        sample["batches_ms"] = times
        sample["ms"] = sum(times[WARM_UP:]) / TIMED
    else:
        sample["ms"] = wall
    return signature, sample


def compare(name, exes, count, folder, root, previous=False):
    warm = name in BATCHES
    script = program(name, folder, root)
    output, records = collect(name, exes, count, lambda exe: run(exe, script, warm), True)
    times = records["median_ms"]
    ratio = "previous_over_current" if previous else "v8_over_octavian"
    records[ratio] = times[1] / times[0]
    return dict(case=name, mode="warm" if warm else "process", sha256=sha(script),
                count=BATCHES.get(name), output=output, **records)


def version(exe, *args):
    proc = subprocess.run([exe, *args], check=True, capture_output=True, timeout=20)
    if proc.stderr or not proc.stdout:
        raise RuntimeError((exe, proc.stdout, proc.stderr))
    return proc.stdout.decode().strip()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("octavian", type=Path)
    parser.add_argument("peer", type=Path, help="d8 or a previous Octavian shell with --previous")
    parser.add_argument("--previous", action="store_true", help="use a previous Octavian build as the peer")
    parser.add_argument("--pairs", type=int, default=10)
    parser.add_argument("--corpus", type=Path, help="verified libraries from tests/bench/corpus.py")
    selection = parser.add_mutually_exclusive_group()
    selection.add_argument("--cases", choices=COLD + tuple(BATCHES), nargs="+", default=COLD + tuple(BATCHES))
    selection.add_argument("--windows", action="store_true", help="vary pending async reads at a fixed record count")
    opts = parser.parse_args()
    if opts.windows:
        opts.cases = tuple(WINDOWS)
    if opts.pairs < 2 or opts.pairs % 2:
        parser.error("use an even number of measured pairs, at least two")
    if sys.platform != "win32":
        parser.error("the peer runner uses Windows CPU and working set counters")
    if not opts.corpus and any(x == "acorn" or x in corpus.PROGRAMS for x in opts.cases):
        parser.error("run tests/bench/corpus.py .tmp/programs and use --corpus .tmp/programs")
    exes = [opts.octavian.resolve(strict=True), opts.peer.resolve(strict=True)]
    other = version(exes[1], "--version") if opts.previous else version(exes[1], "-e", "print(version())")
    versions = [version(exes[0], "--version"), other]
    meta = dict(versions=versions, binaries=[sha(x) for x in exes], pairs=opts.pairs,
                pre_seconds=Quiet.SECONDS, limit_pct=Quiet.LIMIT, excluded_batches=WARM_UP,
                timed_batches=TIMED, start_utc=time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()))
    print(json.dumps(meta), flush=True)
    with tempfile.TemporaryDirectory(prefix="octavian-peer-") as folder:
        for name in opts.cases:
            row = compare(name, exes, opts.pairs, Path(folder), opts.corpus, opts.previous)
            row["end_utc"] = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
            print(json.dumps(row, separators=(",", ":")), flush=True)


if __name__ == "__main__":
    main()
