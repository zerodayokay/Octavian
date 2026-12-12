"""Sample system CPU on Windows without changing priority, affinity or power settings."""

import ctypes
import sys
import time


def system_times():
    if sys.platform != "win32":
        raise RuntimeError("CPU filtering requires Windows GetSystemTimes")
    idle, kernel, user = (ctypes.c_uint64() for _ in range(3))
    if not ctypes.windll.kernel32.GetSystemTimes(ctypes.byref(idle), ctypes.byref(kernel),
                                                ctypes.byref(user)):
        raise ctypes.WinError()
    # GetSystemTimes includes the idle thread in kernel time.
    total = kernel.value + user.value
    return total, total - idle.value


def process_ticks(child):
    """Both process and system counters use 100 ns ticks."""
    creation, exit_time, kernel, user = (ctypes.c_uint64() for _ in range(4))
    if not ctypes.windll.kernel32.GetProcessTimes(
            ctypes.c_void_p(int(child._handle)), ctypes.byref(creation),
            ctypes.byref(exit_time), ctypes.byref(kernel), ctypes.byref(user)):
        raise ctypes.WinError()
    return kernel.value + user.value


def load(before, after, child_ticks=0):
    total = after[0] - before[0]
    if total <= 0:
        raise RuntimeError("system timer did not advance")
    # The counters are quantized independently. A small negative difference is noise.
    return max(0, after[1] - before[1] - child_ticks) * 100 / total


class Quiet:
    """Gate each pair on a quiet window. Account for background work during the pair."""

    SECONDS = 0.75
    LIMIT = 5.0
    TIMEOUT = 600

    def __init__(self):
        self.busy = []
        self.before = None
        self.pre = None
        self.background = None

    def start(self):
        deadline = time.monotonic() + self.TIMEOUT
        while time.monotonic() < deadline:
            self.before = system_times()
            time.sleep(self.SECONDS)
            self.pre = load(self.before, system_times())
            if self.pre <= self.LIMIT:
                return
            self.busy.append(round(self.pre, 3))
        raise RuntimeError("machine remained busy for ten minutes")

    def finish(self, child_ticks):
        # Include the idle window so clock quantization doesn't dominate tiny programs.
        self.background = load(self.before, system_times(), child_ticks)
        return self.background <= self.LIMIT

    def record(self):
        return dict(pre_pct=round(self.pre, 3), other_pct=round(self.background, 3),
                    waiting_pct=self.busy)
