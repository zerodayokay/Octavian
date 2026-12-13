"""Check the benchmark accounting independently of either engine."""

import json
from pathlib import Path
import sys
import unittest
import tempfile
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import corpus
import idle
import paired
import peer


class PairTests(unittest.TestCase):
    def test_gates_subtract_children_from_cpu_time(self):
        self.assertEqual(idle.load((1000, 700), (2000, 900), 150), 5)
        self.assertEqual(idle.load((1000, 700), (2000, 900), 220), 0)
        with self.assertRaises(RuntimeError):
            idle.load((1000, 700), (1000, 700))

    def test_start_waits_for_a_quiet_window(self):
        samples = [(100, 0), (200, 10), (200, 10), (300, 14), (400, 38)]
        gate = idle.Quiet()
        with patch.object(idle, "system_times", side_effect=samples), patch("time.sleep"):
            gate.start()
            self.assertFalse(gate.finish(16))
        self.assertEqual(gate.record(), dict(pre_pct=4, other_pct=6, waiting_pct=[10]))

    def test_prime_and_reject_excluded_without_changing_order(self):
        order = []
        times = iter((90, 99, 50, 60, 2, 8, 6, 4))

        def run(exe):
            order.append(exe)
            n = next(times)
            return b"ok\n", dict(ms=n, peak_bytes=n * 10, cpu_ticks=100)

        with patch.object(paired, "Quiet") as quiet:
            q = quiet.return_value
            q.finish.side_effect = [True, False, True, True]
            q.record.return_value = {}
            output, results = paired.collect("order", ["a", "b"], 2, run, True)
        self.assertEqual(order, list("baababba"))
        self.assertEqual(output, b"ok\n")
        self.assertEqual(results["median_ms"], [3, 7])
        if sys.platform == "win32":
            self.assertEqual(results["median_peak_bytes"], [30, 70])
        self.assertEqual(len(results["rejected"]), 1)
        self.assertEqual([p["first"] for p in results["pairs"]], [0, 1])
        self.assertEqual([args.args for args in q.finish.call_args_list], [(200,)] * 4)

    def test_output_change_in_either_binary_fails(self):
        for i in range(1, 6):
            outputs = [b"ok\n"] * 6
            outputs[i] = b"ok"
            with self.assertRaises(RuntimeError):
                paired.collect("bytes", ["a", "b"], 2, lambda _: (outputs.pop(0), {}), False)

    def test_only_crlf_is_normalized(self):
        self.assertEqual(peer.result(b"1 \r\n2\n", False), ("1 \n2\n", None))
        self.assertNotEqual(peer.result(b"1", False), peer.result(b"1\n", False))

    def test_keep_every_warm_checksum(self):
        n = peer.WARM_UP + peer.TIMED
        checks = list(range(n))
        times = [2] * n
        good = json.dumps(dict(checks=checks, timings=times))
        self.assertEqual(peer.result(good, True), (checks, times))
        for wrong in (checks[:-1], [True] * n, None):
            with self.assertRaises(ValueError):
                peer.result(json.dumps(dict(checks=wrong, timings=times)), True)
        for wrong in (times[:-1], [-1] * n, [0] * n, [1] * peer.WARM_UP + [0] * peer.TIMED):
            with self.assertRaises(ValueError):
                peer.result(json.dumps(dict(checks=checks, timings=wrong)), True)

    def test_module_hash_includes_dependencies_but_ignores_checkout_path(self):
        with tempfile.TemporaryDirectory() as first, tempfile.TemporaryDirectory() as second:
            a, b = (paired.make_graph(folder, 3) for folder in (first, second))
            h = paired.input_hash("graph-3", a)
            self.assertEqual(h, paired.input_hash("graph-3", b))
            (b.parent / "routes/common.mjs").write_bytes(b"export const increment = 2;")
            self.assertNotEqual(h, paired.input_hash("graph-3", b))

    def test_queue_depth_changes_only_the_window(self):
        self.assertFalse(set(peer.WINDOWS).intersection(set(peer.BATCHES) | set(peer.COLD)))
        source = (peer.HERE / "stream-window.js").read_text(encoding="utf-8")
        with tempfile.TemporaryDirectory() as folder:
            for name, depth in peer.WINDOWS.items():
                self.assertGreaterEqual(depth, 1)
                self.assertLessEqual(depth, 30000)
                actual = peer.program(name, Path(folder), None).read_text(encoding="utf-8")
                self.assertEqual(actual.replace(f"const windowSize = {depth};", "const windowSize = 8;"), source)

    def test_inputs_exist_and_cannot_silently_change(self):
        for name in peer.COLD:
            if name in corpus.PROGRAMS:
                self.assertTrue((peer.HERE / "programs" / (name + ".js")).is_file())
                self.assertTrue(set(corpus.PROGRAMS[name]) <= set(corpus.PINS))
            else:
                self.assertTrue(peer.program(name, None, None).is_file())
        self.assertFalse(set(peer.COLD).intersection(peer.BATCHES))
        for name in peer.BATCHES:
            self.assertTrue((peer.HERE / "warm" / (name + ".js")).is_file())
        with self.assertRaises(ValueError):
            corpus.verify("acorn", b"wrong")


if __name__ == "__main__":
    unittest.main()
