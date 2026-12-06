// Why: Defines the global-state hash epilogue appended to differential test scripts so configurations compare reachable global state.
// What: `HashMarker` and `HashEpilogue`.
// How: Traverses `globalThis` own data properties breadth-first without calling getters, `Array.prototype` methods, or `Function.prototype.toString`, skipping `performance`, and printing a salted FNV-1a marker line.

/// The prefix of the line the epilogue prints: U+0001, then `global-hash `.
export const HashMarker = "\u{1}global-hash "

/// The epilogue's source text, appended after a newline and a `;`.
export const HashEpilogue = """
    (function () {
      var seen = [globalThis], ids = typeof Map === "function" ? new Map() : null, h = -2128831035;
      if (ids !== null) ids.set(globalThis, 0);
      function mix(s) {
        s = String(s);
        for (var j = 0; j < s.length; j++) h = Math.imul(h ^ s.charCodeAt(j), 16777619);
        h = Math.imul(h ^ 255, 16777619);
      }
      function id(v) {
        if (ids !== null) {
          var got = ids.get(v);
          if (got !== undefined) return got;
          var idx = seen.length;
          seen[idx] = v;
          ids.set(v, idx);
          return idx;
        }
        for (var n = 0; n < seen.length; n++) if (seen[n] === v) return n;
        seen[seen.length] = v;
        return n;
      }
      function val(v) {
        var t = typeof v;
        if (v === null) mix("null");
        else if (t === "object" || t === "function") mix("o" + id(v));
        else if (t === "number" && v === 0 && 1 / v < 0) mix("number:-0");
        else mix(t + ":" + String(v));
      }
      function props(o, keys) {
        for (var k = 0; k < keys.length; k++) {
          if (o === globalThis && keys[k] === "performance") continue;
          var d = Object.getOwnPropertyDescriptor(o, keys[k]);
          if (d !== undefined && "value" in d) { val(keys[k]); val(d.value); }
        }
      }
      for (var i = 0; i < seen.length; i++) {
        mix("{");
        props(seen[i], Object.getOwnPropertyNames(seen[i]));
        props(seen[i], Object.getOwnPropertySymbols(seen[i]));
      }
      print("\\u0001global-hash " + ("0000000" + (h >>> 0).toString(16)).slice(-8));
    })();

    """
