// Why: top-level script let/const bindings and nursery block growth must behave per ECMA-262 and pass HV1 verification.
// What: tests for top-level script-scope const/let TDZ and redeclaration across scripts, plus 100,000-string nursery block growth.
// How: runs sequential evals in one realm and inspects exception types and heap verification results.

// Runs `src`, which must throw uncaught, and answers whether its exception is a `want_type` with message `want_msg`.
ThrowsWith(w: mut Inside, src: str, want_type: str, want_msg: str): bool {
    if ThrowPhase(w, src).IsNone() {
        return false
    }
    info := w.Describe(w.a, w.TakeException()) else {
        return false
    }
    return info.error_type == want_type && info.message == want_msg
}

ScriptScopeBody(w: mut Inside, p: mut &Probe) {
    // A const of the script scope refuses assignment (9.1.1.1.5 step 5) and keeps its value.
    p.That(Prints(w, "const c1 = 1; try { c1 = 2; } catch (e) { print(e instanceof TypeError, c1); }", "true 1\n"))
    // A let read, typeof'd, assigned or called into before its declaration is in its TDZ (ReferenceError).
    p.That(Prints(w, "try { print(z1); } catch (e) { print(e instanceof ReferenceError); } let z1 = 1; print(z1);", "true\n1\n"))
    p.That(Prints(w, "try { typeof z2; } catch (e) { print(e.message); } let z2;", "z2 is not initialized\n"))
    p.That(Prints(w, "try { z3 = 1; } catch (e) { print(e instanceof ReferenceError); } let z3 = 2; print(z3);", "true\n2\n"))
    p.That(Prints(w, "function r() { return z4; } try { r(); } catch (e) { print(e instanceof ReferenceError); } let z4 = 4; print(r());", "true\n4\n"))
    // A let is writable; a later script reads both kinds through the global paths.
    p.That(Prints(w, "let m1 = 1; m1 = 5;", ""))
    p.That(Prints(w, "m1 += 1; print(m1, c1);", "6 1\n"))
    // A script redeclaring an earlier script's let, or a var as let, or a let as var, is a SyntaxError (16.1.7 steps
    // 3-4), and declares none of its names (`b1` stays undeclared).
    p.That(ThrowsWith(w, "let b1 = 5; let m1 = 2;", "SyntaxError", "m1 has already been declared"))
    p.That(Prints(w, "print(typeof b1, m1);", "undefined 6\n"))
    p.That(Prints(w, "var v1 = 1;", ""))
    p.That(ThrowsWith(w, "let v1 = 2;", "SyntaxError", "v1 has already been declared"))
    p.That(ThrowsWith(w, "var m1;", "SyntaxError", "m1 has already been declared"))
    p.That(ThrowsWith(w, "function c1() {}", "SyntaxError", "c1 has already been declared"))
    p.That(ThrowsWith(w, "const k1 = 1; k1 = 2;", "TypeError", "k1 is read-only"))
    p.That(Prints(w, "print(k1, v1);", "1 1\n"))
    // The script scope comes before the global object (9.1.1.4.6 GetBindingValue, 9.1.1.4.5 SetMutableBinding): a
    // sloppy-created global (configurable) may be shadowed by a later script's let, and functions compiled before
    // that script read and write the let from then on.
    p.That(Prints(w, "g7 = 1; function rd() { return g7; } function wr(v) { g7 = v; } print(rd());", "1\n"))
    p.That(Prints(w, "let g7 = 2; print(rd()); wr(3); print(g7);", "2\n3\n"))
}

test "a script's top-level let and const live in the script scope: TDZ, const, redeclaration across scripts (16.1.7)" (sys: &System) {
    Assert(RunInside(sys, ScriptScopeBody))
}

ConcatRoomBody(w: mut Inside, p: mut &Probe) {
    // Q-R3: 1,000 and then 100,000 concatenations (smoke concat_loop's loop, and the batch's acceptance bound) fill
    // block after block of the agent's nursery, and the heap the strings span still verifies (HV1-lite walks each
    // closed block to its end through its tail filler).
    p.That(Prints(w, "var s = ''; for (var i = 0; i < 1000; i++) s += 'x'; print(s.length);", "1000\n"))
    p.That(Prints(w, "var t = ''; for (var j = 0; j < 100000; j++) t += 'y'; print(t.length, t.charAt(99999));", "100000 y\n"))
    p.That(Prints(w, "var u = ''; for (var k = 0; k < 2000; k++) u = u + 'm(' + k + ')'; print(u.length, u.slice(-7));", "12890 m(1999)\n"))
    p.That((w.VerifyHeap() else { 1 }) == 0)
}

test "Q-R3: octavian runs 100,000 String concatenations, the agent's nursery growing by blocks, and its heap verifies" (sys: &System) {
    Assert(RunInside(sys, ConcatRoomBody))
}
