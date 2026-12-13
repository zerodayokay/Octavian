// Why: module namespace properties are live, read-only views.
// What: a mutable binding and values with distinct SameValue behavior.
// How: import the namespace through both static and dynamic requests.
export let answer = 41;
export function increment() { ++answer; }
export const nan = NaN;
export const zero = -0;
