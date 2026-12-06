// Why: Ray bytecode execution must wire cleanly into runtime.Env exits, catches, $262, and Atomics/SharedArrayBuffer gating.
// What: tests for Ray Env exits, script calls/constructors, catch unwinding, Test262 prelude constructs, wide PCs, getters, $262, and SharedArrayBuffer/Atomics cluster wiring.
// How: evaluates JS snippets via Cluster.Enter and checks printed output and exit behavior.

import oct_exec.runtime
import oct_object.prop
import oct_object.shape
import oct_heap.word
import std.atomic

// True when evaluating `src` succeeds and the host functions wrote exactly `want`; the output is cleared after.
Prints(w: mut Inside, src: str, want: str): bool {
    _ = w.Eval("t.js", src) else {
        w.ClearOutput()
        return false
    }
    got := str.From(w.Output()) else {
        w.ClearOutput()
        return false
    }
    ok := got == want
    w.ClearOutput()
    return ok
}

PrintBody(w: mut Inside, p: mut &Probe) {
    // (a) GetGlobal of a host function, AddImm's int case, CallUndefThis of a native: "3".
    p.That(Prints(w, "print(1+2)", "3\n"))
    // print's ToString of each argument, separated by spaces: a String constant (an atom the unit interned), a
    // String the environment concatenated, a double.
    p.That(Prints(w, "print('a', 'b' + 1, 1.5)", "a b1 1.5\n"))
}

test "octavian runs print(1+2): globals, host natives and atoms through Ray's exits to the environment" (sys: &System) {
    Assert(RunInside(sys, PrintBody))
}

CallsBody(w: mut Inside, p: mut &Probe) {
    // Script functions call script functions: each call pushes its callee's frame and resumes Ray in it; its Return
    // delivers to the call's destination, recursion included.
    p.That(Prints(w, "function f(n) { return n < 2 ? n : f(n - 1) + f(n - 2); } print(f(15))", "610\n"))
    // Properties of an object literal and of a function's prototype object (MakeConstructor), set and read.
    p.That(Prints(w, "var o = { v: 7 }; o.w = o.v + 1; function C() {} C.prototype.k = 3; print(o.w, C.prototype.k)", "8 3\n"))
    // A call at offset 0 (its return state is 0, as a native push's is) delivers to its destination.
    p.That(Prints(w, "function a(g) { return g(); } print(a(function () { return 5; }))", "5\n"))
    // Unbounded recursion through the pushed frames: the depth limit's RangeError unwinds every frame to the catch.
    p.That(Prints(w, "function r() { return r(); } try { r(); } catch (e) { print('deep'); }", "deep\n"))
    // `new`, its `this`, and a property the constructor set.
    p.That(Prints(w, "function P(m) { this.m = m; } var x = new P('q'); print(x.m)", "q\n"))
}

test "octavian runs script calls, objects and constructors through the environment" (sys: &System) {
    Assert(RunInside(sys, CallsBody))
}

ThrowsBody(w: mut Inside, p: mut &Probe) {
    // (c) A TypeError the environment's GetNamed throws, caught in the same function (Ray resumes the throw at the
    // op's own offset, so that frame's handlers are searched), and one thrown in a callee, caught in its caller.
    src := "function f() { try { null.x; } catch (e) { return 1; } return 0; }\nfunction g() { undefined.y; }\nfunction h() { try { g(); } catch (e) { return 2; } return 0; }\nprint(f() + h());"
    p.That(Prints(w, src, "3\n"))
    // The caught value is the thrown one (GetPending moves it out of `cx.pending`), here from a callee's Throw.
    p.That(Prints(w, "function t() { throw 'boom'; } try { t(); } catch (e) { print(e); }", "boom\n"))
    // Uncaught, the Env-side throw ends the script with phase runtime.
    p.That(IsPhase(ThrowPhase(w, "null.x;"), Phase.Runtime))
    p.That(word.IsObject(w.TakeException()))
}

test "octavian catches a throw of an Env-side step in the same function and in a caller" (sys: &System) {
    Assert(RunInside(sys, ThrowsBody))
}

PreludeBody(w: mut Inside, p: mut &Probe) {
    // The shape of test262's harness prelude (assert.js, sta.js): function declarations, properties of function
    // objects and of their prototypes, function expressions assigned to them, then their use.
    src := "function E(m) { if (!(this instanceof E)) return new E(m); this.message = m || ''; }\nE.prototype.toString = function () { return 'E: ' + this.message; };\nE.thrower = function (m) { throw new E(m); };\nvar $DONE = function () { throw 'no'; };\ntry { E.thrower('x'); } catch (e) { print(e.toString(), E('y').message); }"
    p.That(Prints(w, src, "E: x y\n"))
}

test "octavian runs the test262 harness prelude's constructs" (sys: &System) {
    Assert(RunInside(sys, PreludeBody))
}

WideBody(w: mut Inside, p: mut &Probe) {
    // More than 256 constants, so the last global's GetGlobal and SetGlobal carry a Wide prefix: the exit's offset
    // is the prefix byte, which the environment decodes from.
    var src := List[u8].New(w.a)
    for i in 0..300 {
        t := w.a.Fmt("var g{i} = {i};\n", (i: i)) else {
            p.That(false)
            return
        }
        for b in t.AsBytes() {
            src.Push(b) else {
                p.That(false)
                return
            }
        }
    }
    for b in "print(g299 + g1);".AsBytes() {
        src.Push(b) else {
            p.That(false)
            return
        }
    }
    text := str.From(src.Items()) else {
        p.That(false)
        return
    }
    p.That(Prints(w, text, "300\n"))
}

test "octavian resumes after an exit at a Wide-prefixed instruction" (sys: &System) {
    Assert(RunInside(sys, WideBody))
}

// Defines accessor property `name` with getter global `getter` on global object `holder`, from Mk (the accessor
// path alone, apart from the literal's DefineGetter and SetFunctionName); false on any failure.
DefineGetter(w: mut Inside, holder: str, name: str, getter: str): bool {
    hk := w.env.s.InternBytes(w.env.atoms, holder.AsBytes()) else {
        return false
    }
    nk := w.env.s.InternBytes(w.env.atoms, name.AsBytes()) else {
        return false
    }
    gk := w.env.s.InternBytes(w.env.atoms, getter.AsBytes()) else {
        return false
    }
    o := runtime.GenericGetGlobal(mut w.env, hk)
    g := runtime.GenericGetGlobal(mut w.env, gk)
    if !word.IsObject(o) || !word.IsObject(g) {
        return false
    }
    d := runtime.AccessorDescriptor(g, word.Undefined, shape.AttrConfigurable)
    key := prop.AtomPropertyKey(w.env.s.Cells(), nk)
    return runtime.DefineOwnProperty(mut w.env, word.RefIndex(o), key, &d) == word.True
}

GetterBody(w: mut Inside, p: mut &Probe) {
    _ = w.Eval("t.js", "function read(x) { return x.v; } function getter() { return read(this); } function bad() { null.z; } var o = { v: 7 };") else {
        p.That(false)
        return
    }
    // (b) A getter that calls a function that reads a property: GetNamed's accessor path calls the getter through
    // `Env.call` (runtime.Call), which runs it with a nested RunIn whose own exits are performed in turn.
    p.That(DefineGetter(w, "o", "g", "getter") && DefineGetter(w, "o", "t", "bad"))
    p.That(Prints(w, "print(o.g)", "7\n"))
    // A throw out of the nested run (the getter's Env-side GetNamed) reaches the caller's handler.
    p.That(Prints(w, "try { o.t; } catch (e) { print('caught'); }", "caught\n"))
}

test "octavian runs a getter that calls a function that reads a property, and catches its throw" (sys: &System) {
    Assert(RunInside(sys, GetterBody))
}

HostBody(w: mut Inside, p: mut &Probe) {
    // $262.evalScript runs a script in the realm (its var becomes global); $262.gc answers undefined.
    p.That(Prints(w, "$262.evalScript('var q = 40 + 2'); print(q, $262.gc())", "42 undefined\n"))
    // A throw of the evaluated script reaches its caller.
    p.That(Prints(w, "try { $262.evalScript('null.x'); } catch (e) { print('thrown'); }", "thrown\n"))
}

test "octavian's $262: evalScript and gc as native builtin functions on the global object" (sys: &System) {
    Assert(RunInside(sys, HostBody))
}

ThrownBody(w: mut Inside, p: mut &Probe) {
    // The frame loop reports the offset of every abrupt exit (`thrown`): a Throw caught in its own frame, and one in a
    // callee caught by its caller with its value intact.
    p.That(Prints(w, "try { throw 1; } catch (e) { print('in'); }", "in\n"))
    p.That(Prints(w, "function t() { throw 7; } try { t(); } catch (e) { print('caught ' + e); }", "caught 7\n"))
    // An op that leaves the loop for the environment inside a `try` (GetGlobal, CallUndefThis of a native) is an
    // exit, not a throw: it never lands in the handler.
    p.That(Prints(w, "try { print(1); } catch (e) { print('bad'); }", "1\n"))
}

test "octavian reports the frame loop's exit offset: own-frame throws caught, Env exits never caught" (sys: &System) {
    Assert(RunInside(sys, ThrownBody))
}

ValueExitBody(w: mut Inside, p: mut &Probe) {
    // (b) An object literal's getter: SetFunctionName (a value-form fallback) leaves the loop, is performed, and
    // DefineGetter installs the accessor; the getter calls a function declared after it.
    p.That(Prints(w, "var o = { get g() { return f(); } }; function f() { return 7; } print(o.g);", "7\n"))
    // SetFunctionName under a computed key: a String key, and a Number key named by its canonical String.
    p.That(Prints(w, "var m = { ['a' + 'b']: function () {}, [1]: () => 0 }; print(m.ab.name, m[1].name);", "ab 1\n"))
    // typeof answers each type's String, "function" for a callable Object.
    p.That(Prints(w, "print(typeof 1, typeof 'a', typeof print, typeof {}, typeof undefined, typeof null, typeof true);", "number string function object undefined object boolean\n"))
    // `===` and `!==` on two distinct String cells compare their code units.
    p.That(Prints(w, "var a = 'x' + 1; print(a === 'x1', a !== 'x1', a === 'x2');", "true false false\n"))
}

test "octavian performs the value-form fallbacks that need the environment: SetFunctionName, typeof, String ===" (sys: &System) {
    Assert(RunInside(sys, ValueExitBody))
}

SabAbsentBody(w: mut Inside, p: mut &Probe) {
    // SX18: without ClusterOptions.shared_memory, SharedArrayBuffer is omitted from globals and intrinsics.
    p.That(!w.env.realm.SharedMemory())
    p.That(Prints(w, "var missing = false; try { SharedArrayBuffer; } catch (e) { missing = e instanceof ReferenceError; } print(typeof SharedArrayBuffer, missing, Atomics.pause(), Atomics.notify(new Int32Array(new ArrayBuffer(16)), 0, 1));", "undefined true undefined 0\n"))
}

test "SX18: cluster without shared_memory omits SharedArrayBuffer global" (sys: &System) {
    Assert(RunInside(sys, SabAbsentBody))
}

SharedEngineBody(e: mut Engine, sc: &Scope, c: &Case into sc) {
    _ = sc
    a := c.a
    var copts := ClusterOptions.Default()
    copts.shared_memory = true
    var cl := e.NewCluster(a, copts) else {
        c.probe.That(false)
        return
    }
    var p := c.probe
    census := cl.Enter(&*e, a, some(7), mut p, c.body) else {
        c.probe.That(false)
        cl.Close(e)
        return
    }
    // relaxed; read after octavian.Run returns
    c.probe.census_blocks.Store(census.leaked_blocks, atomic.Relaxed)
    cl.Close(e)
}

RunInsideShared(sys: &System, body: InsideBody[&Probe]): bool {
    probe := Probe(seen: atomic.Atomic[u32].New(0), failed: atomic.Atomic[u32].New(0), census_blocks: atomic.Atomic[u64].New(99))
    c := Case(body: body, probe: &probe, a: sys.arena)
    Run[&Case](sys.arena, sys.io, Options.Default(), &c, SharedEngineBody) else {
        return false
    }
    // relaxed; octavian.Run joined the body
    return probe.AllHeld() && probe.census_blocks.Load(atomic.Relaxed) == 0
}

SabEnabledBody(w: mut Inside, p: mut &Probe) {
    // 1. SharedArrayBuffer + DataView + TypedArray + Atomics end-to-end through Ray and runtime.
    p.That(w.env.realm.SharedMemory())
    src1 := "var s = new SharedArrayBuffer(16); var dv = new DataView(s); dv.setInt32(1, 0x11223344, true); var i32 = new Int32Array(s); Atomics.store(i32, 2, 10); var prev = Atomics.add(i32, 2, 5); var cur = Atomics.compareExchange(i32, 2, 15, 99); print(s.byteLength, s.growable, prev, cur, Atomics.load(i32, 2), dv.getInt32(1, true) === 0x11223344);"
    p.That(Prints(w, src1, "16 false 10 15 99 true\n"))

    // 2. Growable SharedArrayBuffer + slice + length-tracking TypedArray + DataView.
    src2 := "var g = new SharedArrayBuffer(8, { maxByteLength: 32 }); var gi = new Int32Array(g); var gdv = new DataView(g, 4); g.grow(16); gi.fill(7, 1, 4); var sl = g.slice(4, 16); var sli = new Int32Array(sl); print(g.byteLength, g.growable, g.maxByteLength, gi.length, gdv.byteLength, Atomics.load(sli, 0), sli.at(2));"
    p.That(Prints(w, src2, "16 true 32 4 12 7 7\n"))

    // 3. Atomics wait/waitAsync/notify/pause run cleanly on SharedArrayBuffer.
    src3 := "var b = new Int32Array(new SharedArrayBuffer(16)); var w1 = Atomics.wait(b, 0, 0, 0); var w2 = Atomics.wait(b, 0, 1, 0); var wa = Atomics.waitAsync(b, 0, 0, 0); var n = Atomics.notify(b, 0, 1); print(w1, w2, wa.async, wa.value, n, Atomics.pause());"
    p.That(Prints(w, src3, "timed-out not-equal false timed-out 0 undefined\n"))

    // 4. Agent reservation budget exceeded throws RangeError.
    w.SetSabBudgetLimit(some(u64(64)))
    p.That(Prints(w, "var ok = false; try { new SharedArrayBuffer(64); } catch (e) { ok = e instanceof RangeError; } print(ok);", "true\n"))
}

test "L6-04: SharedArrayBuffer, Atomics stubs, grow, slice, and budget RangeError via Cluster" (sys: &System) {
    Assert(RunInsideShared(sys, SabEnabledBody))
}
