// SC2's vote on `legacy-regexp` (design/10-scope.md SC2; 17-testing.md 5):
// does the engine expose the Legacy RegExp features proposal's static
// accessors on RegExp, updated by a match of the realm's own RegExp?
// Prints one line: `legacy-regexp exposed` or `legacy-regexp absent`, then
// each property's state for the review.
var names = ["$1", "$9", "input", "$_", "lastMatch", "$&", "lastParen", "$+", "leftContext", "$`", "rightContext", "$'"];
/(a)(b)/.exec("xaby");
var states = [];
var all = true;
for (var i = 0; i < names.length; i++) {
  var d = Object.getOwnPropertyDescriptor(RegExp, names[i]);
  var accessor = d !== undefined && typeof d.get === "function";
  if (!accessor) all = false;
  states.push(names[i] + "=" + (accessor ? "get" : d === undefined ? "none" : "data"));
}
var values = all && RegExp.$1 === "a" && RegExp.lastMatch === "ab" && RegExp.leftContext === "x" && RegExp.rightContext === "y" && RegExp.lastParen === "b" && RegExp.input === "xaby";
print("legacy-regexp", all && values ? "exposed" : "absent");
print(states.join(" "));
