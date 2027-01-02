import {createElement as h} from "react";
import {renderToStaticMarkup as render} from "react-dom/server";

function Greeting({name}) {
  return h("h1", null, "こんにちは、" + name);
}
function Button({active}) {
  return h("button", null, active ? "ログアウト" : "ログイン");
}
function List({items}) {
  return h("ul", null, items.map(({id, name}) => h("li", {key: id}, name)));
}
function Card({children}) {
  return h("section", null, children);
}
function Cart({items}) {
  return h("aside", null, items.length === 0 && h("p", null, "商品を選択"));
}
function Tab({selected}) {
  return h("span", {className: selected ? "tab active" : "tab"}, "在庫");
}
function Badge({messages}) {
  const unread = messages.filter(item => !item.seen);
  return h("strong", null, "未読 " + unread.length);
}

export const views = {
  greeting: render(h(Greeting, {name: "ゆきゆ"})),
  conditional: [true, false].map(active => render(h(Button, {active}))).join("\n"),
  list: render(h(List, {items: [{id: 4, name: "万年筆"}, {id: 8, name: "ノート"}]})),
  children: render(h(Card, null, h("h2", null, "新着"))),
  empty: render(h(Cart, {items: []})),
  classes: render(h(Tab, {selected: true})),
  escape: render(h("p", null, "A & B < C > D")),
  badge: render(h(Badge, {messages: [{seen: true}, {seen: false}, {seen: false}]})),
};
