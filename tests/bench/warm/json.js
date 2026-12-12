// Decode a message, change an item and serialize it for the next consumer.
const body = '{"items":[{"sku":"coffee","cents":425,"qty":3},{"sku":"ჩაი","cents":150,"qty":1}],"paid":true}';

function warmKernel(iteration) {
    const order = JSON.parse(body);
    const qty = (iteration & 15) + 1;
    order.items[0].qty = qty;
    order.id = iteration;
    const text = JSON.stringify(order);
    if (!order.paid || order.items[1].sku !== "ჩაი") throw new Error("order");
    return text.length + text.charCodeAt(text.length - 2) + order.items[0].cents * qty;
}
