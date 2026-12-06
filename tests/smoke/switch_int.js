// Smoke (L-361; L-378 Q7): a switch over integer cases runs through SwitchInt's table (14.12.2): a match, fall
// through, the default in the middle, a Number that is no int32, and -0 selecting case 0.
// expect-exit: 0
// expect-stdout: one
// expect-stdout: two three
// expect-stdout: other
// expect-stdout: other
// expect-stdout: zero
function f(x) {
    switch (x) {
        case 1: return "one";
        case 2: return "two " + g(3);
        default: return "other";
        case 0: return "zero";
    }
}
function g(x) {
    var r = "";
    switch (x) {
        case 3: r = "three"; break;
        case 4: r = "four"; break;
    }
    return r;
}
print(f(1));
print(f(2));
print(f(1.5));
print(f("1"));
print(f(-0));
