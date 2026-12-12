// Why: The CLI must execute TSX with its default JSX factory.
// What: Type erasure, spread props, component calls, nested tags and text.
// How: Render a small receipt with a local factory, without external packages.
// expect-exit: 0
// expect-stdout: <div><b>Tea</b><b>Coffee</b></div>
type Props = { name: string };
const React = {
    createElement(tag: any, props: any, ...children: string[]): string {
        if (typeof tag === "function") return tag(props);
        return "<" + tag + ">" + children.join("") + "</" + tag + ">";
    }
};
function Item({name}: Props): string { return <b>{name}</b>; }
const tea: Props = {name: "Tea"};
const result = <div><Item {...tea}/><Item name="Coffee"/></div>;
print(result);
