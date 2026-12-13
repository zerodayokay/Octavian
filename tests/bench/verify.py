"""Recompute the published tables from the accepted observations, offline by default."""

import argparse
from pathlib import Path
import json
import math
import re
import statistics
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import corpus
import paired
import peer

PAIRS = 10
HOSTS = {"embed-source", "embed-luma", "embed-syntax", "worker-unicode", "module-768", "graph-2048"}
COMPARABLE = {"library-typescript", "library-acorn", "library-esprima"}
POLICIES = {"ray", "helios-o2-forced"}


def require(condition, name, message):
    if not condition:
        raise ValueError(f"{name}: {message}")


def records(path):
    return [json.loads(line) for line in path.read_text(encoding="utf-8").splitlines()]


def check_row(row, meta, previous=False):
    name = row["case"]
    warm = row.get("mode") == "warm"
    limits = meta or row
    require(limits["pre_seconds"] == 0.75 and limits["limit_pct"] == 5, name, "changed CPU gate")
    require(len(row["pairs"]) == PAIRS, name, "wrong sample count")
    require(row["prime"]["first"] == 1, name, "unexpected prime order")
    for i, pair in enumerate(row["pairs"]):
        require(pair["first"] == i % 2, name, "unbalanced pair order")
    for pair in [row["prime"], *row["pairs"]]:
        require(0 <= pair["other_pct"] <= 5, name, "busy pair included")
    for pair in row["rejected"]:
        require(pair["other_pct"] >= 5, name, "quiet pair rejected")
    for pair in [row["prime"], *row["pairs"], *row["rejected"]]:
        require(0 <= pair["pre_pct"] <= 5, name, "busy start")
        require(all(t >= 5 for t in pair["waiting_pct"]), name, "invalid wait")
        require(len(pair["runs"]) == 2, name, "missing run")
        for run in pair["runs"]:
            require(run["ms"] > 0 and run["peak_bytes"] > 0 and run["cpu_ticks"] >= 0, name, "invalid observation")
            if warm:
                batches = run["batches_ms"]
                require(len(batches) == 9 and min(batches) >= 0, name, "bad batches")
                require(run["ms"] == sum(batches[4:]) / 5, name, "wrong batch mean")
            elif meta:
                require(run["ms"] == run["wall_ms"], name, "process time mismatch")

    for key in ("ms", "peak_bytes"):
        for i in (0, 1):
            samples = [pair["runs"][i][key] for pair in row["pairs"]]
            require(statistics.median(samples) == row["median_" + key][i], name, f"wrong {key} median")
    a, b = row["median_ms"]
    ratio = row["previous_over_current" if previous else "v8_over_octavian"] if meta else row["ratio"]
    require(math.isclose(ratio, b / a if meta else a / b, rel_tol=1e-12), name, "wrong ratio")
    if warm:
        require(len(row["output"]) == 9 and row["count"] == peer.BATCHES[name], name, "bad work count")
    else:
        require(row["output" if meta else "stdout"], name, "missing output")
    for digest in limits["binaries"]:
        require(re.fullmatch("[0-9a-f]{64}", digest), name, "invalid binary hash")


def check_directory(root, libraries=None, suite=None):
    meta, *comparison = records(root / "v8.jsonl")
    releases = records(root / "releases.jsonl")
    stream_meta, *windows = records(root / "windows.jsonl")
    for key in ("versions", "binaries", "pairs", "pre_seconds", "limit_pct"):
        require(stream_meta[key] == meta[key], "windows", f"different {key}")
    require([r["case"] for r in windows] == list(peer.WINDOWS), "windows", "wrong set of queue depths")
    for r in windows:
        require(r["output"] == "449985000\n", r["case"], "wrong stream sum")
    require((meta["pairs"], meta["excluded_batches"], meta["timed_batches"]) == (PAIRS, 4, 5),
            "v8", "unexpected sampling plan")
    against_v8 = {r["case"]: r for r in comparison}
    expected = set(peer.COLD) | set(peer.BATCHES)
    require(set(against_v8) == expected and len(comparison) == len(expected), "v8", "case list mismatch")
    previous = {(r["case"], r["config"]) for r in releases}
    expected = {(c, "default") for c in set(paired.FIXTURES) | COMPARABLE | HOSTS}
    expected |= {(name, config) for config in POLICIES for name in ("dynamic-literals", "eval-comments")}
    require(previous == expected and len(releases) == len(expected), "releases", "case list mismatch")
    baseline = next(r["binaries"] for r in releases if not r["case"].startswith("embed-"))
    host = next(r["binaries"] for r in releases if r["case"].startswith("embed-"))
    require(baseline[1] == meta["binaries"][0], "releases", "different candidate shells")
    prior_meta, prior = records(root / "acorn.jsonl")
    require(prior_meta["binaries"] == baseline[::-1], "acorn", "wrong candidate or baseline")
    require(prior["case"] == "acorn" and prior["mode"] == "warm", "acorn", "wrong workload")
    for k in ("pairs", "pre_seconds", "limit_pct", "excluded_batches", "timed_batches"):
        require(prior_meta[k] == meta[k], "acorn", f"different {k}")
    for k in ("sha256", "count", "output"):
        require(prior[k] == against_v8["acorn"][k], "acorn", f"different {k}")
    check_row(prior, prior_meta, previous=True)
    with tempfile.TemporaryDirectory() as work:
        for r in comparison + windows:
            check_row(r, meta)
            name = r["case"]
            mode = "warm" if name in peer.BATCHES else "process"
            require(r["mode"] == mode, name, "wrong timing method")
            if libraries or (name not in corpus.PROGRAMS and name != "acorn"):
                script = peer.program(name, Path(work), libraries)
                require(peer.sha(script) == r["sha256"], name, "different input file")
    for r in releases:
        check_row(r, None)
        name = r["case"]
        require(re.fullmatch("[0-9a-f]{64}", r["sha256"]), name, "invalid program digest")
        require(r["binaries"] == (host if name.startswith("embed-") else baseline), name, "mixed builds")
        if name in against_v8:
            other = against_v8[name]
            require(other["sha256"] == r["sha256"], name, "two versions of the same file")
            require(other["output"] == r["stdout"].replace("\r\n", "\n"), name, "different shell output")
        elif name in paired.FIXTURES:
            require(peer.sha(HERE / (name + ".js")) == r["sha256"], name, "different script")
        elif name.startswith("embed-"):
            require(paired.input_hash(name) == r["sha256"], name, "different host")
        elif name.startswith(("graph-", "module-")):
            generator = paired.make_graph if name.startswith("graph-") else paired.make_module
            with tempfile.TemporaryDirectory() as work:
                script = generator(work, int(name.split("-")[1]))
                require(paired.input_hash(name, script) == r["sha256"], name, "different module graph")
        elif name == "worker-unicode" and suite:
            jobs = paired.worker_input(suite, 32, r["config"])
            require(paired.input_hash(name, requests=jobs) == r["sha256"], name, "different Test262 files")

    for kind, rows in (("V8", comparison), ("windows", windows), ("Acorn history", [prior]), ("releases", releases)):
        pairs = [pair for row in rows for pair in row["pairs"]]
        rejected = sum(len(row["rejected"]) for row in rows)
        waits = sum(len(p["waiting_pct"]) for r in rows for p in [r["prime"], *r["pairs"], *r["rejected"]])
        print(f"{kind}: {len(rows)} programs, {len(pairs)} accepted pairs, {rejected} rejected, {waits} busy windows")
        print("Median background CPU", statistics.median(p["other_pct"] for p in pairs),
              "max", max(p["other_pct"] for p in pairs))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--results", type=Path, default=HERE.parents[1] / "doc/results")
    parser.add_argument("--corpus", type=Path, help="recreate and verify the external library programs too")
    parser.add_argument("--suite", type=Path, help="also check the worker inputs in this Test262 checkout")
    args = parser.parse_args()
    check_directory(args.results, args.corpus, args.suite)
