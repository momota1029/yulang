// Browser reference. Only the tests load React. The Yuami pages run on their own.
import {createElement as h, useReducer, useState} from "react";
import {createRoot} from "react-dom/client";

const output = (id, text) => h("output", {"data-id": id}, text);
const button = (id, title, onClick) => h("button", {"data-id": id, onClick}, title);

function Cart() {
  const [count, dispatch] = useReducer((n, action) => {
    if (action === "clear") return 0;
    return Math.min(4, Math.max(0, n + action));
  }, 1);
  return h("section", null,
    output("total", count + " 冊　合計 " + count * 480 + " 円"),
    button("minus", "1 冊減らす", () => dispatch(-1)),
    button("plus", "1 冊増やす", () => dispatch(1)),
    button("clear", "空にする", () => dispatch("clear")),
    output("remaining", count === 4 ? "在庫分をすべて選択中" : "あと " + (4 - count) + " 冊追加可能"));
}

function Panels() {
  const [open, setOpen] = useState(null);
  const answers = {
    paper: "方眼は 5 mm 間隔。1 冊 48 枚入り。",
    size: "A5 判。横 148 mm、縦 210 mm。",
    shipping: "送料は 3 冊まで 180 円。",
  };
  const topic = (key, title) => button(key, title, () => setOpen(id => id === key ? null : key));
  return h("section", null,
    topic("paper", "用紙"), topic("size", "サイズ"), topic("shipping", "配送"),
    output("answer", answers[open] ?? "項目を選ぶと詳細が開く。もう一度押すと閉じる。"));
}

function Checklist() {
  const [done, setDone] = useState([]);
  const items = ["検品", "包装", "発送"];
  const task = (id, name) => button(id, name, () => setDone(old =>
    old.includes(name) ? old.filter(x => x !== name) : [...old, name]));
  const pending = items.filter(name => !done.includes(name));
  return h("section", null,
    output("tasks", items.map(name => (done.includes(name) ? "✓ " : "○ ") + name).join("\n")),
    task("inspect", "検品"), task("pack", "包装"), task("send", "発送"),
    output("progress", pending.length ? "残り " + pending.length + " 件" : "発送完了"));
}

function Search() {
  const [keyword, setKeyword] = useState("");
  const products = ["方眼ノート A5", "無地ノート A6", "方眼メモ A6", "万年筆", "青インク"];
  const results = products.filter(name => name.includes(keyword.trim()));
  return h("section", null,
    h("textarea", {"data-id": "keyword", value: keyword, onChange: e => setKeyword(e.target.value)}),
    button("grid", "方眼", () => setKeyword("方眼")),
    button("small", "A6", () => setKeyword("A6")),
    button("clear", "すべて", () => setKeyword("")),
    output("count", results.length + " 件"), output("results", results.join("\n") || "該当なし"));
}

const components = {cart: Cart, panels: Panels, checklist: Checklist, search: Search};
createRoot(document.querySelector("#screen")).render(h(components[location.hash.slice(1)]));
