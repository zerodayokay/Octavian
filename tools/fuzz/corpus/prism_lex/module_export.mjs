export default async function* f(a = 1_000n) { yield await a; }
