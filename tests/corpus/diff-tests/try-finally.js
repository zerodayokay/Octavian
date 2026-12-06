// try, catch and finally: completion values and overriding (diff-tests seed).
function f1() { try { return "try"; } finally { print("finally 1"); } }
function f2() { try { return "try"; } finally { return "finally"; } }
function f3() { try { throw new TypeError("t"); } catch (e) { return e.name; } finally { print("finally 3"); } }
function f4() {
  var log = [];
  for (var i = 0; i < 3; i++) {
    try {
      if (i === 1) continue;
      log.push("t" + i);
    } finally {
      log.push("f" + i);
    }
  }
  return log.join(",");
}
function f5() {
  try {
    try { throw new RangeError("inner"); }
    finally { print("inner finally"); }
  } catch (e) {
    return "caught " + e.name + " " + e.message;
  }
}
print(f1(), f2(), f3(), f4(), f5());
try { null.x; } catch (e) { print(e instanceof TypeError, e.name); }
try { undefinedName; } catch (e) { print(e.name); }
var e = "outer";
try { throw 1; } catch (e) { e = 2; }
print(e);
try { throw { code: 42 }; } catch (err) { print("code", err.code); }
