// Why: A closure that exceeds the inline limit keeps every capture in a list.
// What: Read, update and re-capture the first and last variables, across GC.
// How: Construct closures just below and above the cutoff, then hot-call them.
// expect-args: --nursery=8
// expect-exit: 0
// expect-stdout: wide captures ok
function make(n, nested) {
    const names = Array.from({length: n}, (_, i) => "x" + i);
    const init = names.map((name, i) => "let " + name + "=" + (i + 1) + ";").join("");
    const last = names[n - 1];
    const result = nested ? "return function read() { return [sum, x0, " + last + "]; };" :
        "return [sum, x0, " + last + "];";
    return Function(init + "return function advance(d) {" +
        "const sum = " + names.join("+") + "; x0 += d; " + last + " -= d;" +
        result + "}")();
}
for (const n of [63, 64, 65, 96]) {
    const f = make(n, true);
    const direct = make(n, false);
    const before = f(0);
    for (let i = 1; i <= 256; i++) {
        const read = f(1);
        if (i === 128) $262.gc();
        const [sum, lo, hi] = read();
        const now = direct(1);
        if (now[0] !== sum || now[1] !== lo || now[2] !== hi) throw new Error("direct " + n);
        if (sum !== n * (n + 1) / 2 || lo !== i + 1 || hi !== n - i) {
            throw new Error("mutated capture " + n + " at " + i);
        }
    }
    if (before()[1] !== 257) throw new Error("shared cell");
}
print("wide captures ok");
