// Each key is the path of one independent Yuami program without .yu.
// Arrays of numbers use the spacing of Yuami's list display.
const list = values => JSON.stringify(values).replaceAll(",", ", ");
const lines = (...rows) => rows.join("\n");

const titles = ["空", "水", "雲", "花", "雪"];
const start = (2 - 1) * 3;
const items = [{price: 480, qty: 2}, {price: 150, qty: 3}];
const xs = [10, 30, 40];
const queue = [3, 5, 8, 13];
const products = [{name: "ペン", qty: 2}, {name: "本", qty: 0}, {name: "紙", qty: 5}];
const points = [5, 3, 8];

export const arrays = {
  page: titles.slice(start, start + 3).join(" / "),
  pins: ["draft", "review"].concat(["layout", "proof"]).join(" > "),
  checkout: items.reduce((total, item) => total + item.price * item.qty, 0),
  steps: ["入力", "確認", "送信"].slice(0, 2).map((title, i) => (i + 1) + ". " + title).join(" → "),
  recent: list([1, 4, 7, 10, 11].toReversed().slice(0, 3)),
  insert: lines(list(xs.toSpliced(1, 0, 20)), list(xs)),
  move: list([...queue.slice(1), queue[0]]),
  stock: products.filter(p => p.qty > 0).map(p => p.name).join(", "),
  transpose: ["Aki", "Yuki", "Hana"].map((name, i) => name + "=" + points[i]).join("&"),
  range: list(Array.from({length: 6}, (_, i) => i * 20)),
};

const graphemes = new Intl.Segmenter("ja", {granularity: "grapheme"});
export const strings = {
  tags: " art , , code, type , ".split(",").map(s => s.trim()).filter(Boolean).join(" / "),
  mentions: "cc @yuki and @hana".split(" ").filter(s => s.startsWith("@")).map(s => s.slice(1)).join(","),
  preview: Array.from(graphemes.segment("👩‍💻éの記録"), p => p.segment).slice(0, 2).join("") + "…",
  route: "/books//yuami/intro/".split("/").filter(Boolean).length,
  template: "未読 (" + 7 + ")",
  meter: "■".repeat(3) + "□".repeat(8 - 3),
  replace: "assets/icons/edit.svg".replaceAll("/", " › "),
  extension: ["main.yu", "icon.png", "index.yu", "note.yu.old"].filter(s => s.endsWith(".yu")).length,
};

const orders = [{shipped: true, amount: 120}, {shipped: false, amount: 90}, {shipped: true, amount: 60}];
const shipped = orders.filter(row => row.shipped);
const guide = {name: "紙の見本帳", edition: 3};
const prices = [{price: 250, sale: true}, {price: 200, sale: false}, {price: 370, sale: true}];
const rows = [[3, 5, 7], [2, 4, 6]];
const data = [{id: 2, paid: true}, {id: 1, paid: false}, {id: 5, paid: true}];
const group = paid => data.filter(row => row.paid === paid).map(row => row.id);
const filters = {size: "A5", color: "", page: "2"};
export const records = {
  profile: ({name: "Yuki", contact: {address: "yuki@example.org", public: true}}).contact.address,
  caption: guide.name + " 第" + guide.edition + "版",
  summary: shipped.length + " 件 / " + shipped.reduce((a, r) => a + r.amount, 0) + " 円",
  keys: [...new Set(["C", "A", "C", "D", "A"])].join(","),
  prices: list(prices.map(item => item.sale ? item.price - 50 : item.price)),
  columns: list(rows[0].map((_, i) => rows.map(row => row[i]))),
  partition: lines(list(group(true)), list(group(false))),
  query: new URLSearchParams(Object.entries(filters).filter(([, v]) => v)).toString(),
};

const colors = [{id: 7, name: "青"}, {id: 4, name: "黄"}, {id: 7, name: "赤"}];
const pages = ["guide", "empty", "api"];
const links = page => page === "empty" ? [] : [page + "/ja", page + "/en"];
export const search = {
  some: [5, 0, 3].some(n => n === 0) ? "要補充" : "在庫あり",
  every: [70, 60, 80].every(n => n >= 60) ? "全員合格" : "再試験あり",
  contains: ["pdf", "svg", "png"].includes("svg") ? "許可" : "拒否",
  item: colors.find(row => row.id === 7)?.name ?? "該当なし",
  position: ["予約済", "使用中", "空席", "空席"].findIndex(s => s === "空席"),
  missing: ["logo.svg", "index.html"].find(s => s.endsWith(".css")) ?? "default.css",
  paths: pages.map(links).flat().join(", "),
  choices: pages.flatMap(links).join(", "),
};

const actions = ["add", "add", "reset", "remove", "add"];
const update = (n, action) => action === "add" ? n + 1 : action === "remove" ? Math.max(0, n - 1) : 0;
const before = [{id: 3, name: "紙"}, {id: 7, name: "鉛筆"}];
const after = before.map(item => item.id === 7 ? {...item, name: "色鉛筆"} : item);
const toggle = (keys, key) => keys.includes(key) ? keys.filter(k => k !== key) : [...keys, key];
const add = n => n + 1;
const double = n => n * 2;
export const state = {
  reducer: actions.reduce(update, 0),
  rename: lines(after.map(item => item.name).join(" / "), before[1].name),
  remove: list([2, 9, 5].filter(id => id !== 9)),
  undo: ["原稿", "初校", "再校"].slice(0, -1).at(-1) ?? "空",
  toggle: list([2, 3, 2, 7].reduce(toggle, [])),
  queue: [add, double, add].reduce((n, fn) => fn(n), 2),
};
