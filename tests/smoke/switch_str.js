// Smoke (L-361; L-378 Q7): a switch over string cases (14.12.2), matched by code units, a String built at run time
// included, and the default.
// expect-exit: 0
// expect-stdout: apple
// expect-stdout: pear
// expect-stdout: none
function f(s) {
    switch (s) {
        case "a": return "apple";
        case "pe" + "ar": return "pear";
        default: return "none";
    }
}
print(f("a"));
print(f("p" + "ear"));
print(f(1));
