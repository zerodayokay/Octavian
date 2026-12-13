// Why: a short concatenation can straddle a word or a nursery block boundary.
// What: compare all split points across flat cells and the first few ropes.
// How: warm one add site and check each byte against the two original strings.
// expect-args: --nursery=8
// expect-exit: 0
// expect-stdout: concat boundaries ok
function combine(a, b) { return a + b; }
const left = "aB!\0@0123456789_xyz";
const right = ".~Q/68 -p=ft%";
const lhs = [];
const rhs = [];
for (let i = 0; i <= 64; i++) {
    lhs.push(left.slice(0, i % left.length) + left.repeat((i / left.length) | 0));
    rhs.push(right.repeat((i / right.length) | 0) + right.slice(0, i % right.length));
}
for (let pass = 0; pass < 4; pass++) {
    for (let n = 0; n <= 64; n++) {
        for (let split = 0; split <= n; split++) {
            const a = lhs[split];
            const b = rhs[n - split];
            const result = combine(a, b);
            if (result.length !== n) throw new Error("length");
            // These ranges are disjoint and cover the whole result. Compare
            // both in bulk, then read the two code units at the join directly.
            if (!result.startsWith(a) || !result.endsWith(b)) throw new Error("text " + n + "/" + split);
            if (split && result.charCodeAt(split - 1) !== a.charCodeAt(split - 1)) throw new Error("left");
            if (split < n && result.charCodeAt(split) !== b.charCodeAt(0)) throw new Error("right");
        }
    }
}
print("concat boundaries ok");
