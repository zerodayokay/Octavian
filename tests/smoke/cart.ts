// Why: Plain .ts scripts should run directly, without a compiler step.
// What: Exercise generic erasure, lookup tables, and enum operations.
// How: Add up line items from a typed map and check the aggregate.
// expect-exit: 0
// expect-stdout: 4050
enum Count { Single = 1, Pair = 2 }
type Line<T> = { id: T; count: Count };
function price<T>(line: Line<T>, prices: Map<T, number>): number {
    const cents = prices.get(line.id);
    if (cents === undefined) throw new Error("unknown price");
    return line.count * cents;
}
const catalog = new Map<string, number>([["a", 1750], ["b", 550]]);
const order: Line<string>[] = [{id: "a", count: Count.Pair}, {id: "b", count: Count.Single}];
print(order.reduce((total, line) => total + price(line, catalog), 0));
