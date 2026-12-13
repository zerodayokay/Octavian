// A real dependency with both erased declarations and runtime state.
export interface Order { sku: string; price: number; quantity: number; }
export enum Kind { Sale = 1, Refund = -1 }
export class Cart {
    #total = 0;
    constructor(readonly currency: string) {}
    add(order: Order, kind: Kind = Kind.Sale): void {
        this.#total += order.price * order.quantity * kind;
    }
    receipt(): string {
        return this.currency + " " + (this.#total / 100).toFixed(2);
    }
}
