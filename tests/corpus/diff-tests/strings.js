// String methods without regular expressions (diff-tests seed).
var s = "The quick brown fox";
print(s.length, s.charAt(4), s.charCodeAt(1), s.indexOf("o"), s.lastIndexOf("o"), s.indexOf("zz"));
print(s.slice(4, 9), s.slice(-3), s.substring(9, 4), s.split(" ").join("|"), s.split("").length, s.split(" ", 2).join("+"));
print(s.toUpperCase(), s.toLowerCase(), "ab".repeat(3), "5".padStart(3, "0"), "5".padEnd(3, "*"), "  t  ".trim() + "|");
print(s.includes("quick"), s.startsWith("The"), s.endsWith("x"), s.replace("quick", "slow"), "a-b-c".replaceAll("-", "+"));
var astral = "a\uD83D\uDE00b";
print(astral.length, astral.charCodeAt(1), astral.codePointAt(1), String.fromCharCode(72, 105), String.fromCodePoint(0x1F600).length);
print("b" > "a", "B" < "a", "10" < "9", "abc" < "abd", ["b", "a", "C"].sort().join());
var built = "";
for (var i = 0; i < 50; i++) built += String.fromCharCode(97 + (i * 7) % 26);
print(built, built.length);
print(`template ${s.length} ${1 + 1}`, String(null), String(undefined), String(true), [1, [2, 3]] + "", {} + "");
