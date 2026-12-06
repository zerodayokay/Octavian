// Date in UTC only, so every engine and time zone agrees (diff-tests seed; 17 4.3).
var d = new Date(Date.UTC(2024, 1, 29, 23, 59, 58, 999));
print(d.toISOString(), d.getTime(), d.getUTCDay(), d.getUTCFullYear(), d.getUTCMonth(), d.getUTCDate());
d.setUTCMilliseconds(1001);
print(d.toISOString(), JSON.stringify({ d: d }));
print(Date.UTC(1970, 0, 1), Date.UTC(-1, 0), new Date(8.64e15).toISOString(), isNaN(new Date(8.64e15 + 1).getTime()));
print(Date.parse("2001-02-03T04:05:06.007Z"), Date.parse("2001-02-03"), new Date(0).toISOString());
var e = new Date(NaN);
try { e.toISOString(); } catch (err) { print(err.name); }
print(String(e), e.getUTCHours());
