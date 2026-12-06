// Why: Provides the uniform `print` and `normalize(kind, value)` JavaScript prelude prepended to cross-engine test programs.
// What: `NormMarker` and `Prelude`.
// How: Closes over built-in functions via top-level `var` bindings and normalizes implementation-defined outputs (`math` via 1-ulp `NormMarker` printing, `date-parse`, `native-tostring`, `nan-bits`, `sort`, `intl`).

/// The prefix of the line `normalize("math", v)` prints: U+0001, then
/// `norm math `, then the value as `String(v)` writes it, `-0` for -0.
export const NormMarker = "\u{1}norm math "

/// The prelude's source text. The runner writes it, a newline, and the
/// program into one file per run, defining both helpers with top-level `var`
/// and closing over built-ins so user script mutations do not alter them.
export const Prelude = """
var normalize = (function (out, str, is, slice, sort, TypeError) {
  "use strict";
  return function normalize(kind, value) {
    switch (kind) {
      case "math":
        out("\\u0001norm math " + (is(value, -0) ? "-0" : str(value)));
        return 0;
      case "date-parse": return 0;
      case "native-tostring": return "function () { [native code] }";
      case "nan-bits": return 0;
      case "sort": return sort.call(slice.call(value));
      case "intl": return "";
    }
    throw new TypeError("normalize: unknown kind");
  };
})(print, String, Object.is, Array.prototype.slice, Array.prototype.sort, TypeError);
var print = (function (out, str) {
  "use strict";
  return function print() {
    var s = "";
    for (var i = 0; i < arguments.length; i++) {
      if (i > 0) s += " ";
      s += str(arguments[i]);
    }
    out(s);
  };
})(print, String);
"""
