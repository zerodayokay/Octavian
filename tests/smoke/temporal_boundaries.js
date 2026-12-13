// Why: exact calendar boundaries and non-hour DST changes can silently lose time.
// What: Check signed rounding, month arithmetic, option order and date limits.
// How: Use the 30-minute spring transition on Lord Howe Island and collect
// inside observable option getters to exercise temporary roots.
// expect-args: --nursery=8
// expect-exit: 0
// expect-stdout: temporal boundaries ok
const { Duration, Instant, PlainDate, PlainYearMonth, ZonedDateTime } = Temporal;
function eq(actual, expected) {
    if (actual !== expected) throw Error(String(actual) + " != " + String(expected));
}
function throws(ctor, run) {
    try { run(); } catch (e) {
        if (e instanceof ctor) return;
        throw e;
    }
    throw Error("expected " + ctor.name);
}

const start = ZonedDateTime.from("2024-10-06T00:00[Australia/Lord_Howe]");
const end = start.add({ days: 1 });
eq(start.hoursInDay, 23.5);
eq(start.until(end, { largestUnit: "minute" }).minutes, 1410);
const d = Duration.from({ hours: 23, minutes: 20 });
const units = { largestUnit: "day", smallestUnit: "hour" };
eq(d.round({ ...units, relativeTo: start, roundingMode: "ceil" }).toString(), "P1DT1H");
eq(d.negated().round({ ...units, relativeTo: end, roundingMode: "floor" }).toString(), "-P1DT1H");

const reference = PlainDate.from("2024-03-01");
const weeks = { largestUnit: "month", smallestUnit: "week", relativeTo: reference };
eq(Duration.from({ days: 39 }).round(weeks).toString(), "P1M1W");
eq(reference.until("2024-04-01", { ...weeks, roundingMode: "ceil" }).toString(), "P1M");
const ym = PlainYearMonth.from("2020-11");
eq(ym.until("2023-07", { smallestUnit: "month", roundingIncrement: 5 }).toString(), "P2Y5M");
eq(PlainYearMonth.from("+275760-09").subtract("P1M").month, 8);
throws(RangeError, () => ym.add("P1D"));
throws(RangeError, () => ym.until("2021-11", { roundingIncrement: 100000000 }));
throws(TypeError, () => reference.with({ monthCode: { toString() { return 12; } } }));

const order = [];
const instant = new Instant(0n);
throws(RangeError, () => instant.until(instant, {
    get largestUnit() { order.push("largest"); return "day"; },
    get roundingIncrement() { order.push("step"); $262.gc(); return 1; },
    get roundingMode() { order.push("mode"); return "floor"; },
    get smallestUnit() { order.push("smallest"); return "hour"; }
}));
eq(order.join(), "largest,step,mode,smallest");
const limit = new ZonedDateTime(8640000000000000000000n, "UTC");
eq(Duration.compare("PT1M", "PT1S", { relativeTo: limit }), 1);
throws(RangeError, () => d.total({ unit: "hours", relativeTo: limit }));
print("temporal boundaries ok");
