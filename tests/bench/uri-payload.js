// Why: Web apps transmit paths and query text containing punctuation and Unicode.
// What: Encode then decode a large value in both URI modes.
// How: Compare the complete results and sum the exact encoded lengths.
const chunk = "/v1/q?key=book &value=żółć+128#\ud83d\ude00\n";
const chunks = 1024;
const rounds = 48;
const source = chunk.repeat(chunks);
let total = 0;
for (let i = 0; i < rounds; ++i) {
    const uri = encodeURI(source);
    const component = encodeURIComponent(source);
    if (decodeURI(uri) !== source || decodeURIComponent(component) !== source) {
        throw new Error("bad round trip");
    }
    total += uri.length + component.length;
}
const uriText = "/v1/q?key=book%20&value=%C5%BC%C3%B3%C5%82%C4%87+128#%F0%9F%98%80%0A";
const componentText = "%2Fv1%2Fq%3Fkey%3Dbook%20%26value%3D%C5%BC%C3%B3%C5%82%C4%87%2B128%23%F0%9F%98%80%0A";
if (total !== rounds * chunks * (uriText.length + componentText.length)) throw new Error("bad size");
print(total);
