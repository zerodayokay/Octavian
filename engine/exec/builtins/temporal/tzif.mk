// Why: Temporal instants span a wider range than std.time.Time.
// What: A read-only TZif v2+ transition table and POSIX footer evaluator.
// How: Decode the standard library database in place over signed epoch seconds.

// --- Zero-allocation TZif v2+ transition & POSIX TZ footer evaluator ---

const TzifHeaderLen: int = 44
const MinUtoff: i64 = -89_999
const MaxUtoff: i64 = 93_599
const NoStartSec: i64 = -9_223_372_036_854_775_807 - 1
const NoEndSec: i64 = 9_223_372_036_854_775_807

const RuleNone: u8 = 0
const RuleFixed: u8 = 1
const RuleDst: u8 = 2

const DateJulian: u8 = 0
const DateZero: u8 = 1
const DateMonth: u8 = 2

struct TzRuleDate {
    form: u8
    day: int
    month: int
    week: int
    secs: i64
}

struct TzRule {
    kind: u8
    std: i32
    dst: i32
    start: TzRuleDate
    end: TzRuleDate
}

struct TzPeriod {
    start: i64
    end: i64
    off: i32
}

struct TzifView {
    data: []u8
    body: int
    timecnt: int
    typecnt: int
    charcnt: int
    tb: int
    first_off: i32
    rule: TzRule
}

NoTzRule(): TzRule {
    d := TzRuleDate(form: DateMonth, day: 0, month: 1, week: 1, secs: 0)
    return TzRule(kind: RuleNone, std: 0, dst: 0, start: d, end: d)
}

Be32(data: []u8, i: int): u32 {
    return (u32(data[i]) << 24) | (u32(data[i + 1]) << 16) | (u32(data[i + 2]) << 8) | u32(data[i + 3])
}

Be64(data: []u8, i: int): i64 {
    hi := u64(Be32(data, i))
    lo := u64(Be32(data, i + 4))
    return Trunc[i64]((hi << 32) | lo)
}

struct TzifHeader {
    version: u8
    isutcnt: int
    isstdcnt: int
    leapcnt: int
    timecnt: int
    typecnt: int
    charcnt: int
}

ReadTzifHeader(data: []u8, at: int): ?TzifHeader {
    if data.Len() - at < TzifHeaderLen {
        return none
    }
    if data[at] != b'T' || data[at + 1] != b'Z' || data[at + 2] != b'i' || data[at + 3] != b'f' {
        return none
    }
    v := data[at + 4]
    if v != 0 && v != b'2' && v != b'3' && v != b'4' {
        return none
    }
    var c: [6]int = [0; 6]
    for k in 0..6 {
        n := Be32(data, at + 20 + 4 * k)
        if Cast[int](n) > data.Len() {
            return none
        }
        c[k] = int(n)
    }
    return some(TzifHeader(version: v, isutcnt: c[0], isstdcnt: c[1], leapcnt: c[2], timecnt: c[3], typecnt: c[4], charcnt: c[5]))
}

TzifBlockLen(h: &TzifHeader, tb: int): int {
    return h.timecnt * tb + h.timecnt + h.typecnt * 6 + h.charcnt + h.leapcnt * (tb + 4) + h.isstdcnt + h.isutcnt
}

IsAsciiAlpha(c: u8): bool {
    return (c >= b'a' && c <= b'z') || (c >= b'A' && c <= b'Z')
}

IsAsciiDigit(c: u8): bool {
    return c >= b'0' && c <= b'9'
}

struct RuleScan {
    s: []u8
    i: int
}

RuleScan.Name(mut self): bool {
    s := self.s
    if self.i < s.Len() && s[self.i] == b'<' {
        var j := self.i + 1
        for j < s.Len() && s[j] != b'>' {
            c := s[j]
            if !IsAsciiAlpha(c) && !IsAsciiDigit(c) && c != b'+' && c != b'-' {
                return false
            }
            j += 1
        }
        if j >= s.Len() || j - self.i - 1 < 3 {
            return false
        }
        self.i = j + 1
        return true
    }
    var j := self.i
    for j < s.Len() && IsAsciiAlpha(s[j]) {
        j += 1
    }
    if j - self.i < 3 {
        return false
    }
    self.i = j
    return true
}

RuleScan.Num(mut self, lo: int, hi: int, max: int): ?int {
    s := self.s
    var v := 0
    var k := 0
    for self.i < s.Len() && k < hi && IsAsciiDigit(s[self.i]) {
        v = v * 10 + int(s[self.i] - b'0')
        self.i += 1
        k += 1
    }
    if k < lo || v > max {
        return none
    }
    return some(v)
}

RuleScan.Offset(mut self, max: int): ?i64 {
    s := self.s
    var neg := false
    if self.i < s.Len() && (s[self.i] == b'+' || s[self.i] == b'-') {
        neg = s[self.i] == b'-'
        self.i += 1
    }
    h := self.Num(1, 3, max) else {
        return none
    }
    var secs := Cast[i64](h) * 3600
    if self.i < s.Len() && s[self.i] == b':' {
        self.i += 1
        m := self.Num(2, 2, 59) else {
            return none
        }
        secs += Cast[i64](m) * 60
        if self.i < s.Len() && s[self.i] == b':' {
            self.i += 1
            sec := self.Num(2, 2, 59) else {
                return none
            }
            secs += Cast[i64](sec)
        }
    }
    return some(if neg { -secs } else { secs })
}

RuleScan.Date(mut self): ?TzRuleDate {
    s := self.s
    if self.i >= s.Len() {
        return none
    }
    var d := TzRuleDate(form: DateZero, day: 0, month: 0, week: 0, secs: 7200)
    if s[self.i] == b'J' {
        self.i += 1
        n := self.Num(1, 3, 365) else {
            return none
        }
        if n < 1 {
            return none
        }
        d.form = DateJulian
        d.day = n
    } else if s[self.i] == b'M' {
        self.i += 1
        m := self.Num(1, 2, 12) else {
            return none
        }
        if m < 1 || self.i >= s.Len() || s[self.i] != b'.' {
            return none
        }
        self.i += 1
        w := self.Num(1, 1, 5) else {
            return none
        }
        if w < 1 || self.i >= s.Len() || s[self.i] != b'.' {
            return none
        }
        self.i += 1
        wd := self.Num(1, 1, 6) else {
            return none
        }
        d.form = DateMonth
        d.month = m
        d.week = w
        d.day = wd
    } else {
        n := self.Num(1, 3, 365) else {
            return none
        }
        d.day = n
    }
    if self.i < s.Len() && s[self.i] == b'/' {
        self.i += 1
        t := self.Offset(167) else {
            return none
        }
        d.secs = t
    }
    return some(d)
}

ParseTzRule(s: []u8): ?TzRule {
    var r := NoTzRule()
    if s.Len() == 0 {
        return some(r)
    }
    var p := RuleScan(s: s, i: 0)
    if !p.Name() {
        return none
    }
    std_off := p.Offset(24) else {
        return none
    }
    r.std = Cast[i32](-std_off)
    r.kind = RuleFixed
    if p.i == s.Len() {
        return some(r)
    }
    if !p.Name() {
        return none
    }
    r.kind = RuleDst
    r.dst = r.std + 3600
    if p.i < s.Len() && s[p.i] != b',' {
        dst_off := p.Offset(24) else {
            return none
        }
        r.dst = Cast[i32](-dst_off)
    }
    if p.i == s.Len() {
        r.start = TzRuleDate(form: DateMonth, day: 0, month: 3, week: 2, secs: 7200)
        r.end = TzRuleDate(form: DateMonth, day: 0, month: 11, week: 1, secs: 7200)
        return some(r)
    }
    if s[p.i] != b',' {
        return none
    }
    p.i += 1
    r.start = p.Date() else {
        return none
    }
    if p.i >= s.Len() || s[p.i] != b',' {
        return none
    }
    p.i += 1
    r.end = p.Date() else {
        return none
    }
    if p.i != s.Len() {
        return none
    }
    return some(r)
}

RuleDayOfYear(y: i64, d: &TzRuleDate): i64 {
    if d.form == DateJulian {
        n := Cast[i64](d.day - 1)
        return if MathematicalInLeapYear(y) == 1 && d.day >= 60 { n + 1 } else { n }
    }
    if d.form == DateZero {
        return Cast[i64](d.day)
    }
    first := EpochDaysFromISODate(ISODate(year: y, month: Cast[i32](d.month), day: 1))
    wd1 := Cast[int](FloorModI64(first + 4, 7))
    var day := 1 + (d.day - wd1 + 7) % 7 + 7 * (d.week - 1)
    dim := Cast[int](ISODaysInMonth(y, Cast[i32](d.month)))
    if day > dim {
        day -= 7
    }
    return first + Cast[i64](day - 1) - EpochDaysFromISODate(ISODate(year: y, month: 1, day: 1))
}

TzRule.At(&self, u: i64): TzPeriod {
    if self.kind != RuleDst {
        return TzPeriod(start: NoStartSec, end: NoEndSec, off: self.std)
    }
    y := EpochDaysToISODate(FloorDivI64(u, SecondsPerDay)).year
    abs := EpochDaysFromISODate(ISODate(year: y, month: 1, day: 1)) * SecondsPerDay
    next := EpochDaysFromISODate(ISODate(year: y + 1, month: 1, day: 1)) * SecondsPerDay
    var s := abs + RuleDayOfYear(y, &self.start) * SecondsPerDay + self.start.secs - Cast[i64](self.std)
    var e := abs + RuleDayOfYear(y, &self.end) * SecondsPerDay + self.end.secs - Cast[i64](self.dst)
    var outer := self.std
    var inner := self.dst
    if e < s {
        tmp_t := s
        s = e
        e = tmp_t
        tmp_o := outer
        outer = inner
        inner = tmp_o
    }
    if u < s {
        return TzPeriod(start: abs, end: if s < next { s } else { next }, off: outer)
    }
    if u >= e {
        return TzPeriod(start: if e > abs { e } else { abs }, end: next, off: outer)
    }
    return TzPeriod(start: if s > abs { s } else { abs }, end: if e < next { e } else { next }, off: inner)
}

OpenTzif(data: []u8): ?TzifView {
    h1 := ReadTzifHeader(data, 0) else {
        return none
    }
    var h := h1
    var body := TzifHeaderLen
    var tb := 4
    var r := NoTzRule()
    if h1.version == 0 {
        if TzifHeaderLen + TzifBlockLen(&h1, 4) != data.Len() {
            return none
        }
    } else {
        at := TzifHeaderLen + TzifBlockLen(&h1, 4)
        h2 := ReadTzifHeader(data, at) else {
            return none
        }
        if h2.version != h1.version {
            return none
        }
        h = h2
        body = at + TzifHeaderLen
        tb = 8
        foot := body + TzifBlockLen(&h2, 8)
        if foot >= data.Len() || data[foot] != 0x0A || data[data.Len() - 1] != 0x0A || data.Len() - foot < 2 {
            return none
        }
        tz_rule := data[foot + 1..data.Len() - 1]
        r = ParseTzRule(tz_rule) else {
            return none
        }
    }
    if h.typecnt < 1 || h.typecnt > 256 || h.charcnt < 1 || data.Len() - body < TzifBlockLen(&h, tb) {
        return none
    }
    types := body + h.timecnt * tb + h.timecnt
    first := Cast[i64](Trunc[i32](Be32(data, types)))
    if first < MinUtoff || first > MaxUtoff {
        return none
    }
    return some(TzifView(
        data: data,
        body: body,
        timecnt: h.timecnt,
        typecnt: h.typecnt,
        charcnt: h.charcnt,
        tb: tb,
        first_off: Cast[i32](first),
        rule: r,
    ))
}

TzifView.Trans(&self, i: int): i64 {
    if self.tb == 8 {
        return Be64(self.data, self.body + 8 * i)
    }
    return Cast[i64](Trunc[i32](Be32(self.data, self.body + 4 * i)))
}

TzifView.OffAtIndex(&self, i: int): ?i32 {
    k := int(self.data[self.body + self.timecnt * self.tb + i])
    if k >= self.typecnt {
        return none
    }
    types := self.body + self.timecnt * self.tb + self.timecnt
    utoff := Cast[i64](Trunc[i32](Be32(self.data, types + 6 * k)))
    if utoff < MinUtoff || utoff > MaxUtoff {
        return none
    }
    return some(Cast[i32](utoff))
}

TzifView.IndexAt(&self, u: i64): int {
    if self.timecnt == 0 || u < self.Trans(0) {
        return -1
    }
    var lo := 0
    var hi := self.timecnt
    for hi - lo > 1 {
        mid := lo + (hi - lo) / 2
        if self.Trans(mid) <= u {
            lo = mid
        } else {
            hi = mid
        }
    }
    return lo
}

TzifView.OffsetAt(&self, u: i64): ?i32 {
    n := self.timecnt
    if n == 0 {
        return some(if self.rule.kind == RuleNone { self.first_off } else { self.rule.At(u).off })
    }
    if u < self.Trans(0) {
        return some(self.first_off)
    }
    i := self.IndexAt(u)
    if i == n - 1 && self.rule.kind != RuleNone {
        return some(self.rule.At(u).off)
    }
    return self.OffAtIndex(i)
}

TzifView.PeriodOf(&self, i: int, u: i64): ?TzPeriod {
    n := self.timecnt
    if n == 0 {
        if self.rule.kind == RuleNone {
            return some(TzPeriod(start: NoStartSec, end: NoEndSec, off: self.first_off))
        }
        return some(self.rule.At(u))
    }
    if i < 0 {
        return some(TzPeriod(start: NoStartSec, end: self.Trans(0), off: self.first_off))
    }
    off := self.OffAtIndex(i) else { return none }
    if i < n - 1 {
        return some(TzPeriod(start: self.Trans(i), end: self.Trans(i + 1), off: off))
    }
    if self.rule.kind == RuleNone {
        return some(TzPeriod(start: self.Trans(i), end: NoEndSec, off: off))
    }
    p := self.rule.At(u)
    ti := self.Trans(i)
    return some(TzPeriod(start: if p.start < ti { ti } else { p.start }, end: p.end, off: p.off))
}
