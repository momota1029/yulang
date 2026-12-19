import { draw, region, remember } from "../../../web/playground/preview/paper.js";

const host = acquireVsCodeApi();
const $ = id => document.getElementById(id);
const desk = $("desk"), paper = $("paper"), selection = $("selection"), status = document.querySelector("footer");
const t = (ja,en) => document.documentElement.lang === "ja" ? ja : en;
const send = message => host.postMessage(message);
let info, revision, shown, zoom, serial = 0, requested, valid = false, reset = true;
function area() {
    return region(info, {width:desk.clientWidth,height:desk.clientHeight,top:desk.scrollTop,zoom});
}
function refresh() {
    if (!info || !desk.clientWidth) return;
    const a = area();
    $("zoom").textContent = a.percent + "%";
    $("pages").textContent = (Math.min(info.count,1 + Math.floor((desk.scrollTop+desk.clientHeight/2)/a.stride)))+" / "+info.count;
    const same = shown && shown.first === a.first && shown.pages.length === a.end - a.first;
    if (same && shown.revision === revision && !reset) {
        requested = undefined;
        paint(a);
        return;
    }
    if (requested && requested.first === a.first && requested.end === a.end && requested.revision === revision) return;
    requested = {kind:"view",serial:++serial,revision,first:a.first,end:a.end,base:same ? shown.revision : null,reset};
    send(requested);
}
function splice(old, part) {
    return old.slice(0,part.start).concat(part.items,old.slice(part.end));
}
function frame(msg) {
    // Even a superseded frame may carry an outline needed by its successor.
    remember(msg.paths);
    if (msg.revision !== revision || msg.serial !== requested?.serial) return;
    requested = undefined;
    reset = false;
    const view = JSON.parse(msg.view);
    if (msg.patch) {
        view.pages = view.pages.map((part,i) => splice(shown.pages[i],part));
        view.map = {file:shown.map.file,entries:splice(shown.map.entries,view.entries)};
    }
    const text = msg.selection.map((runs, i) => runs ?? shown.text[i]);
    shown = {...info,...view,revision,links:msg.links,text};
    const a = area();
    paint(a);
    if (valid) {
        $("pdf").disabled = false;
        status.textContent = t("ドラッグで文字を選択 · クリックで原稿へ · リンク上では Alt＋クリック","Drag to select · Click to edit · Alt+click on links to edit");
    }
    if (a.first !== view.first || a.end - a.first !== view.pages.length) refresh();
}
function paint(a) {
    draw(paper,shown,a);
    const pages = new Map([...selection.children].map(el => [el.dataset.page,el]));
    for (const [i, canvas] of [...paper.children].entries()) {
        const page = canvas.dataset.page, runs = shown.text[i];
        let sheet = pages.get(page);
        pages.delete(page);
        if (!sheet) {
            sheet = document.createElement("div");
            sheet.className = "sheet";
            sheet.dataset.page = page;
            selection.insertBefore(sheet,selection.children[i] ?? null);
        }
        Object.assign(sheet.style, {
            top:canvas.style.top, left:canvas.style.left,
            width:shown.width+"px", height:shown.height+"px",
            transform:"scale("+a.width/shown.width+")",
        });
        if (sheet.runs !== runs) {
            sheet.runs = runs;
            sheet.replaceChildren(lines(runs));
        }
    }
    for (const sheet of pages.values()) sheet.remove();
}

// Use one inline flow per baseline so copying a line does not add
// newlines between clusters. Only the selection paints over the canvas.
const measure = document.createElement("canvas").getContext("2d");
measure.font = "16px monospace";
function lines(runs) {
    const fragment = document.createDocumentFragment();
    let line, baseline, right;
    for (const [x,y,size,width,text] of runs) {
        if (baseline !== y || x < right - .5) {
            line = document.createElement("div");
            line.className = "line";
            line.style.left = x+"px";
            line.style.top = (y-.85*size)+"px";
            line.style.fontSize = size+"px";
            fragment.append(line);
            baseline = y;
            right = x;
        }
        const slot = document.createElement("span"), ink = document.createElement("i");
        slot.style.marginLeft = (x-right)+"px";
        slot.style.width = width+"px";
        slot.style.height = size+"px";
        ink.textContent = text;
        ink.style.transform = "scale("+width/(measure.measureText(text).width || width)+","+size/16+")";
        slot.append(ink);
        line.append(slot);
        right = x+width;
    }
    return fragment;
}

function move(p) {
    const a = area(), y = p.page*a.stride+(a.stride-a.height)+p.top*a.height/info.height;
    desk.scrollTop = y - desk.clientHeight * .36;
    const x = p.left * a.width/info.width;
    if (x < desk.scrollLeft || x > desk.scrollLeft + desk.clientWidth - 40) desk.scrollLeft = x - desk.clientWidth/2;
    refresh();
}
function under(event) {
    const hit = event.target.closest("[data-page]");
    const canvas = hit && paper.querySelector('canvas[data-page="'+hit.dataset.page+'"]');
    if (!(canvas instanceof HTMLCanvasElement) || !valid || shown?.revision !== revision) return;
    const box = canvas.getBoundingClientRect();
    const x = (event.clientX-box.left)*info.width/box.width, y = (event.clientY-box.top)*info.height/box.height;
    return p => p.page === Number(canvas.dataset.page) && x>=p.left && x<p.right && y>=p.top && y<p.bottom;
}
$("book").onmousemove = event => {
    const contains = under(event);
    if (contains) event.target.style.cursor = !event.altKey && shown.links.some(contains) ? "pointer" : "text";
};
$("book").onclick = event => {
    if (!window.getSelection().isCollapsed) return;
    const contains = under(event);
    if (!contains) return;
    const link = !event.altKey && shown.links.find(contains);
    if (link) return move({page:link.to,left:link.x,top:link.y});
    const match = shown.map.entries.find(item => contains(item.placement));
    if (match) send({kind:"jump",revision,file:match.file || shown.map.file,...match.source});
};
function scale(step) {
    if (!info) return;
    const a = area(), anchor = desk.scrollTop / a.stride;
    zoom = step ? Math.max(.25,Math.min(3,(zoom || a.percent/100)+step)) : undefined;
    refresh();
    desk.scrollTop = anchor * area().stride;
}
$("minus").onclick = () => scale(-.15);
$("plus").onclick = () => scale(.15);
$("fit").onclick = () => scale(0);
$("pdf").onclick = () => send({kind:"export"});
desk.onscroll = refresh;
new ResizeObserver(refresh).observe(desk);
window.addEventListener("message", ({data:msg}) => {
    switch (msg.kind) {
        case "book":
            revision = msg.revision;
            info = msg.info;
            valid = true;
            status.className = "";
            refresh();
            break;
        case "cursor":
            if (valid && revision === msg.revision) move(msg.placement);
            break;
        case "frame": frame(msg); break;
        case "refresh": reset = true; requested = undefined; refresh(); break;
        case "error":
        case "editing":
            valid = false;
            $("pdf").disabled = true;
            status.className = msg.kind;
            status.textContent = msg.message || t("組版中…","Typesetting…");
            if (msg.kind === "error" && shown) status.textContent += t("（前の紙面を表示中）"," (showing previous pages)");
            break;
    }
});
send({kind:"ready"});
