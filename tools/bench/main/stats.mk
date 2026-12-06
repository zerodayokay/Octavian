// Why: Computes distribution-free medians and 95% confidence intervals matching `mk bench` statistics.
// What: `Stats`, `MaxTimes`, and `MedianCI`.
// How: Sorts a copy of `times` and walks exact `binomial(m, 1/2)` terms from `2^-m` to pick order statistics `[x(k), x(m-k+1)]` with `P(X < k) <= 2.5%` (requiring at least 6 samples).

/// A run's median and the 95% interval of the median, in nanoseconds; ok
/// is false below 6 times, where no order statistic gives 95%.
export struct Stats {
    /// The median.
    export median: f64
    /// The interval's lower end.
    export lo: f64
    /// The interval's upper end.
    export hi: f64
    /// Whether the interval is a 95% one.
    export ok: bool
}

/// The most times MedianCI takes: 2^-m, the binomial's first term, stays
/// above f64's smallest normal number up to m = 1022.
export const MaxTimes = 1000

/// MedianCI is the median of times and the interval [x(k), x(m-k+1)] of
/// the sorted times, k the largest with P(X < k) <= 2.5% for X ~
/// binomial(m, 1/2). O(m log m); sorts a copy in a. times.Len() must be at
/// most MaxTimes.
export MedianCI(a: &Arena, times: []f64): OutOfMemory!Stats {
    m := times.Len()
    if m == 0 {
        return Stats(median: 0.0, lo: 0.0, hi: 0.0, ok: false)
    }
    var copy := List[f64].New(a)
    for t in times {
        try copy.Push(t)
    }
    var s := copy.Done()
    s.Sort(fn(x: &f64, y: &f64): bool { return *x < *y })
    med := if m % 2 == 1 { s[m / 2] } else { (s[m / 2 - 1] + s[m / 2]) / 2.0 }
    // The binomial's terms by p(j + 1) = p(j) (m - j) / (j + 1) from
    // p(0) = 2^-m, so no log-gamma is needed.
    var p := 1.0
    for i in 0..m {
        _ = i
        p /= 2.0
    }
    var cdf := 0.0
    var k := 0
    for j in 0..m {
        cdf += p
        if cdf > 0.025 {
            break
        }
        k = j + 1
        p = p * Cast[f64](m - j) / Cast[f64](j + 1)
    }
    if k == 0 {
        return Stats(median: med, lo: s[0], hi: s[m - 1], ok: false)
    }
    return Stats(median: med, lo: s[k - 1], hi: s[m - k], ok: true)
}
