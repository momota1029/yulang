export const $ = id => document.getElementById(id);
const choice = new URLSearchParams(location.search).get("lang");
export const lang = choice === "ja" || choice === "en" ? choice : navigator.language.startsWith("ja") ? "ja" : "en";
export const t = (ja, en) => lang === "ja" ? ja : en;
export const editorURL = id => "../index.html?project=" + encodeURIComponent(id) + "&ui=" + lang;

export function el(tag, text, className) {
    const node = document.createElement(tag);
    if (text !== undefined) node.textContent = text;
    if (className) node.className = className;
    return node;
}

const icons = {
    plus: "M12 4v16M4 12h16",
    close: "M5 5l14 14M19 5 5 19",
    menu: "M3 6h18M3 12h18M3 18h18",
    external: "M14 4h6v6M20 4l-9 9M10 5H4v15h15v-6",
    disk: "M2 4h20v13H2zM8 21h8M12 17v4",
    globe: "M22 12a10 10 0 1 1-20 0 10 10 0 1 1 20 0M2 12h20M12 2q-9 10 0 20 9-10 0-20",
    upload: "M12 16V3M6 9l6-6 6 6M3 15v6h18v-6",
    download: "M12 3v13M6 10l6 6 6-6M3 15v6h18v-6",
    search: "M18 10.5a7.5 7.5 0 1 1-15 0 7.5 7.5 0 1 1 15 0M16 16l5 5",
    edit: "M4 15 16 3l5 5L9 20l-6 1zM13 6l5 5",
    copy: "M8 8h13v13H8zM16 5V3H3v13h2",
    all: "M3 3h7v7H3zM14 3h7v7h-7zM3 14h7v7H3zM14 14h7v7h-7z",
    folder: "M2 5h8l2 3h10v12H2z",
    trash: "M3 6h18M9 6V3h6v3M5 6l1 15h12l1-15M10 10v7M14 10v7",
    restore: "M3 11a9 9 0 1 1 2 7M3 4v7h7",
    file: "M5 2h9l5 5v15H5zM14 2v6h5M9 12h6M9 16h6",
    stack: "M2 7l10-5 10 5-10 5zM2 12l10 5 10-5M2 17l10 5 10-5",
    star: "m12 2 3 6.5 7 1-5 5 1.2 7-6.2-3.4-6.2 3.4 1.2-7-5-5 7-1Z",
    more: "M5 12a.7.7 0 1 0 .1 0M12 12a.7.7 0 1 0 .1 0M19 12a.7.7 0 1 0 .1 0",
};

export function icon(key) {
    const svg = document.createElementNS("http://www.w3.org/2000/svg", "svg");
    svg.setAttribute("viewBox", "0 0 24 24");
    svg.setAttribute("aria-hidden", "true");
    const path = document.createElementNS(svg.namespaceURI, "path");
    path.setAttribute("d", icons[key]);
    svg.append(path);
    return svg;
}

export function button(label, symbol, action, style) {
    const node = el("button", undefined, style);
    node.type = "button";
    if (symbol) node.append(icon(symbol));
    if (style === "icon") node.ariaLabel = node.title = label;
    else node.append(el("span", label));
    node.onclick = action;
    return node;
}

export function notice(message, failed = false) {
    const line = $("notice");
    line.hidden = !message;
    line.textContent = message;
    line.classList.toggle("error", failed);
}

document.documentElement.lang = lang;
$("brand").href += "?lang=" + lang;
document.title = "Yumark · " + t("プロジェクト", "Projects");
for (const node of document.querySelectorAll("[data-en]")) {
    node.textContent = t(node.textContent, node.dataset.en);
}
for (const node of document.querySelectorAll("[data-label]")) {
    node.title = node.ariaLabel = t(node.ariaLabel, node.dataset.label);
}
$("search").placeholder = $("search").ariaLabel;
if (lang === "en") {
    Object.assign($("locale"), {textContent: "日本語", href: "?lang=ja", lang: "ja"});
}
for (const node of document.querySelectorAll("[data-icon]")) node.prepend(icon(node.dataset.icon));
