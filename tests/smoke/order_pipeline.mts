// Why: TypeScript modules should run end to end, including dynamic imports.
// What: Mix type erasure, enum values, parameter properties and private fields.
// How: Reuse a cart through asynchronous events and a collection.
// expect-args: --nursery=8
// expect-exit: 0
// expect-stdout: GEL 16.50
import type { Order } from "./fixtures/order.ts";
import { Cart, Kind } from "./fixtures/order.ts";
async function* events(rows: string[]): AsyncGenerator<Order> {
    for (const row of rows) yield JSON.parse(row) as Order;
}
const cart = new Cart("GEL");
const rows = [
    '{"sku":"ჩაი","price":425,"quantity":4}',
    '{"sku":"return","price":50,"quantity":1}'
];
for await (const order of events(rows)) {
    cart.add(order, order.sku === "return" ? Kind.Refund : Kind.Sale);
    $262.gc();
}
const lib = await import("./fixtures/order.ts");
if (lib.Cart !== Cart || Kind[Kind.Sale] !== "Sale") throw new Error("module identity");
print(cart.receipt());
