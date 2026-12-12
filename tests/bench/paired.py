"""Compare two local Octavian binaries in alternating, fresh-process pairs.

Print one JSON record per fixture including raw samples. The first pair warms
the filesystem and checks the output. Run from the repository root.
"""

import argparse
import ctypes
import hashlib
import json
from pathlib import Path
import statistics
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
import corpus
from idle import Quiet, process_ticks

MAX_RETRIES = 12

FIXTURES = (
    "buffer-move", "buffer-reuse",
    "collection-clear", "collection-miss", "collection-refill",
    "json/export-fields", "json/order-prices", "json/order-response",
    "replace-csv", "replace-unicode", "last-index-path", "order-batches",
    "scan-frames", "scan-ids", "sort-pixels", "sort-samples",
    "promise-pump", "codec-base64", "codec-hex", "unicode-blocks", "proxy-calls",
    "argument-batches", "uri-payload", "uri-scalars", "object-rest",
    "async-stream", "generator-stream", "router-patterns", "derived-batches",
    "descriptor-batches", "pack-samples", "array-batches", "error-paths", "private-records",
    "dynamic-literals", "eval-comments",
)


def peak_working_set(child):
    """Read the Windows process high-water mark before closing its handle."""
    if sys.platform != "win32":
        return None

    class ProcessMemoryCounters(ctypes.Structure):
        _fields_ = [
            ("cb", ctypes.c_uint32),
            ("faults", ctypes.c_uint32),
            ("peak", ctypes.c_size_t),
            ("unused", ctypes.c_size_t * 7),
        ]

    counters = ProcessMemoryCounters()
    counters.cb = ctypes.sizeof(counters)
    handle = ctypes.c_void_p(int(child._handle))
    if not ctypes.windll.psapi.GetProcessMemoryInfo(handle, ctypes.byref(counters), counters.cb):
        raise ctypes.WinError()
    return counters.peak


def worker_input(root, count, config):
    """Replay distinct, unmodified Unicode cases in a single warm cluster."""
    directory = root / "test/built-ins/RegExp/property-escapes/generated"
    files = sorted(directory.glob("Script_-_*.js"), key=lambda path: path.name)[:count]
    if len(files) != count:
        raise ValueError(f"need {count} pinned Script tests in {directory}")
    lines = []
    for index, path in enumerate(files, 1):
        request = dict(id=index, path=path.resolve().as_posix(), mode="sloppy",
                       includes=["assert.js", "sta.js", "regExpUtils.js"],
                       canBlock=True, configuration=config, timeout_ms=10000)
        request["async"] = False
        lines.append(json.dumps(request) + "\n")
    return "".join(lines).encode()


def checked_results(stdout, count):
    """Check every result, then compare the entire response apart from elapsed time."""
    rows = [json.loads(line) for line in stdout.splitlines()]
    if len(rows) != count:
        raise RuntimeError(f"received {len(rows)} results, expected {count}")
    for index, row in enumerate(rows, 1):
        if row["id"] != index or row["status"] != "pass":
            raise RuntimeError((index, row))
        del row["ms"]
    digest = hashlib.sha256(json.dumps(rows, sort_keys=True).encode()).hexdigest()
    return f"{count} pass {digest}".encode()


def make_module(directory, count):
    """Generate a wide namespace in reverse order and read every live export."""
    folder = Path(directory)
    source = "".join(f"export let item{i:05} = {i};\n" for i in reversed(range(count)))
    (folder / "items.mjs").write_text(source, encoding="utf8", newline="\n")
    entry = folder / "main.mjs"
    entry.write_text(
        'import * as items from "./items.mjs";\n'
        'const keys = Object.keys(items);\n'
        f'if (keys.length !== {count}) throw new Error("missing exports");\n'
        'let sum = 0;\n'
        'for (let i = 0; i < 16; ++i) {\n'
        '    for (let j = 0; j < keys.length; ++j) sum += items[keys[j]];\n'
        '}\n'
        f'if (sum !== {8 * count * (count - 1)}) throw new Error("invalid bindings");\n'
        'print(keys.length, keys[0], keys[keys.length - 1], sum);\n', encoding="utf8", newline="\n")
    return entry


def make_graph(directory, count):
    """Share dependencies through relative aliases and check single evaluation."""
    folder = Path(directory)
    routes = folder / "routes"
    routes.mkdir()
    entry = folder / "main.mjs"
    (routes / "common.mjs").write_text(
        'globalThis.loads = (globalThis.loads || 0) + 1;\n'
        'export const increment = 1;\n', encoding="utf8", newline="\n")
    imports = []
    uses = []
    for i in range(count):
        name = f"generated-route-{i:05}.mjs"
        dep = "./common.mjs" if i % 2 else "../routes/common.mjs"
        (routes / name).write_text(
            f'import {{increment}} from "{dep}";\n'
            'globalThis.loads++;\n'
            f'export const value = {i} + increment;\n', encoding="utf8", newline="\n")
        imports.append(f'import {{value as v{i}}} from "./routes/{name}";\n')
        uses.append(f"sum += v{i};\n")
    entry.write_text(
        "".join(imports) + "let sum = 0;\n" + "".join(uses) +
        f'if (sum !== {count * (count + 1) // 2} || globalThis.loads !== {count + 1}) '
        'throw new Error("unexpected module graph");\n'
        'print(globalThis.loads, sum);\n', encoding="utf8", newline="\n")
    return entry


def measure(exe, case, config, requests=None, entry=None):
    args = [f"--config={config}"]
    if case.startswith("embed-"):
        args = [case.removeprefix("embed-")]
    elif entry:
        if case not in corpus.PROGRAMS:
            args.append("--module")
        args.append(str(entry))
    else:
        args.append("--test262" if requests else f"tests/bench/{case}.js")
    command = [str(exe), *args]
    start = time.perf_counter_ns()
    with subprocess.Popen(command, stdin=subprocess.PIPE if requests else None,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE) as child:
        try:
            timeout = max(60, requests.count(b"\n") * 10) if requests else 180
            stdout, stderr = child.communicate(input=requests, timeout=timeout)
        except subprocess.TimeoutExpired:
            child.kill()
            child.wait()
            raise
        elapsed = (time.perf_counter_ns() - start) / 1_000_000
        if child.returncode or stderr or not stdout:
            raise RuntimeError((command, child.returncode, stdout, stderr))
        if requests:
            stdout = checked_results(stdout, requests.count(b"\n"))
        return stdout, dict(ms=elapsed, peak_bytes=peak_working_set(child),
                            cpu_ticks=process_ticks(child) if sys.platform == "win32" else None)


def collect(name, exes, count, run, quiet):
    """Prime once, alternate the first executable and retry the same order if busy."""
    reference = None
    pairs, rejected = [], []
    prime = None
    for index in range(count + 1):
        order = (0, 1) if index % 2 else (1, 0)
        for _ in range(MAX_RETRIES):
            gate = Quiet() if quiet else None
            if gate:
                gate.start()
            runs = [None, None]
            for i in order:
                output, runs[i] = run(exes[i])
                if reference is None:
                    reference = output
                if output != reference:
                    raise RuntimeError((name, exes[i], reference, output))
            record = dict(first=order[0], runs=runs)
            if gate:
                accepted = gate.finish(sum(row["cpu_ticks"] for row in runs))
                record.update(gate.record())
                if not accepted:
                    rejected.append(record)
                    continue
            if index:
                pairs.append(record)
            else:
                prime = record
            break
        else:
            raise RuntimeError(f"{name}: too many busy pairs")

    def medians(key):
        return [statistics.median(pair["runs"][i][key] for pair in pairs) for i in (0, 1)]

    return reference, dict(median_ms=medians("ms"),
                           median_peak_bytes=medians("peak_bytes") if sys.platform == "win32" else [None, None],
                           prime=prime, pairs=pairs, rejected=rejected)


def tree_hash(root, paths):
    """Identify the entire program independently of its checkout directory."""
    h = hashlib.sha256()
    for path in sorted(paths, key=lambda path: path.relative_to(root).as_posix()):
        h.update(path.relative_to(root).as_posix().encode("utf-8") + b"\0")
        h.update(hashlib.sha256(path.read_bytes()).digest())
    return h.hexdigest()


def input_hash(case, entry=None, requests=None):
    here = Path(__file__).resolve().parent
    if case.startswith("embed-"):
        root = here / "embed"
        return tree_hash(root, (root / "pkg.mk", root / "main/main.mk"))
    if requests:
        jobs = [json.loads(line) for line in requests.splitlines()]
        paths = [Path(job["path"]) for job in jobs]
        # Find the test/ directory above built-ins, independently of the drive.
        root = next(p.parent for p in paths[0].parents if p.name == "test")
        harness = {root / "harness" / name for job in jobs for name in job["includes"]}
        return tree_hash(root, [*paths, *harness])
    if entry and entry.suffix == ".mjs":
        return tree_hash(entry.parent, entry.parent.rglob("*.mjs"))
    return hashlib.sha256((entry or here / (case + ".js")).read_bytes()).hexdigest()


def compare(binaries, case, pairs, config, requests=None, entry=None, quiet=False):
    started = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
    hashes = [hashlib.sha256(exe.read_bytes()).hexdigest() for exe in binaries]
    output, records = collect(case, binaries, pairs,
                              lambda exe: measure(exe, case, config, requests, entry), quiet)
    times = records["median_ms"]
    digest = input_hash(case, entry, requests)
    return dict(case=case, config=config, stdout=output.decode("utf-8"), start_utc=started, sha256=digest,
                end_utc=time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
                binaries=hashes, pre_seconds=Quiet.SECONDS if quiet else None,
                limit_pct=Quiet.LIMIT if quiet else None, ratio=times[0] / times[1], **records)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("baseline", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--pairs", type=int, default=8)
    parser.add_argument("--config", choices=("default", "ray", "glint-first", "helios-o1-forced", "helios-o2-forced"), default="default")
    parser.add_argument("--quiet", action="store_true", help="gate each pair on background CPU usage (Windows)")
    parser.add_argument("--corpus", type=Path, help="verified libraries from tests/bench/corpus.py")
    workloads = parser.add_mutually_exclusive_group()
    workloads.add_argument("--cases", nargs="+", choices=FIXTURES + tuple(corpus.PROGRAMS), default=FIXTURES)
    workloads.add_argument("--worker-suite", type=Path, help="use this pinned Test262 checkout")
    workloads.add_argument("--embed", action="store_true", help="compare two tests/bench/embed binaries")
    workloads.add_argument("--module-exports", type=int, help="benchmark a generated ES module of this width")
    workloads.add_argument("--module-graph", type=int, help="benchmark this many imports with a shared dependency")
    parser.add_argument("--worker-count", type=int, default=32)
    args = parser.parse_args()
    if args.quiet and sys.platform != "win32":
        parser.error("--quiet uses Windows CPU counters")
    if args.pairs < 2 or args.pairs % 2:
        parser.error("use a positive even number of pairs to balance execution order")
    binaries = [args.baseline.resolve(strict=True), args.candidate.resolve(strict=True)]
    if args.embed:
        if args.config != "default":
            parser.error("embedding workloads use the default engine configuration")
        for workload in ("source", "luma", "syntax"):
            print(json.dumps(compare(binaries, f"embed-{workload}", args.pairs, args.config, quiet=args.quiet)), flush=True)
    elif args.module_exports is not None or args.module_graph is not None:
        generator, label, count = ((make_graph, "graph", args.module_graph) if args.module_graph is not None
                                   else (make_module, "module", args.module_exports))
        if not 1 <= count <= 100_000:
            parser.error("choose 1 to 100000 imports or exports")
        with tempfile.TemporaryDirectory() as folder:
            entry = generator(folder, count)
            case = f"{label}-{count}"
            print(json.dumps(compare(binaries, case, args.pairs, args.config, entry=entry, quiet=args.quiet)), flush=True)
    elif args.worker_suite:
        if args.worker_count < 1:
            parser.error("worker count must be positive")
        jobs = worker_input(args.worker_suite, args.worker_count, args.config)
        print(json.dumps(compare(binaries, "worker-unicode", args.pairs, args.config, jobs, quiet=args.quiet)), flush=True)
    else:
        if not args.corpus and any(x in corpus.PROGRAMS for x in args.cases):
            parser.error("run tests/bench/corpus.py .tmp/programs and use --corpus .tmp/programs")
        with tempfile.TemporaryDirectory(prefix="octavian-paired-") as folder:
            for fixture in args.cases:
                program = None
                if fixture in corpus.PROGRAMS:
                    program = corpus.program(args.corpus, Path(folder), fixture)
                row = compare(binaries, fixture, args.pairs, args.config, entry=program, quiet=args.quiet)
                print(json.dumps(row, separators=(",", ":")), flush=True)
