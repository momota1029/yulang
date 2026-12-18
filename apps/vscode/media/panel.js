import { draw, region, remember } from "../../../web/playground/preview/paper.js";

const host = acquireVsCodeApi();
const $ = id => document.getElementById(id);
const desk = $("desk"), paper = $("paper"), mark = $("mark"), status = document.querySelector("footer");
const t = (ja,en) => document.documentElement.lang === "ja" ? ja : en;
const send = message => host.postMessage(message);
let info, revision, shown, zoom, marker, serial = 0, requested, valid = false, reset = true;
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
        draw(paper,shown,a);
        highlight();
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
    shown = {...info,...view,revision,links:msg.links};
    const a = area();
    draw(paper,shown,a);
    highlight();
    if (valid) {
        $("pdf").disabled = false;
        status.textContent = t("クリックで原稿へ · リンク上では Alt＋クリック","Click to edit · Alt+click on links to edit");
    }
    if (a.first !== view.first || a.end - a.first !== view.pages.length) refresh();
}
function highlight() {
    mark.hidden = true;
    if (!marker || !valid || shown?.revision !== revision) return;
    const p = marker, canvas = paper.querySelector('canvas[data-page="'+p.page+'"]');
    if (!canvas) return;
    const scale = canvas.clientWidth/info.width;
    Object.assign(mark.style, {
        left:(paper.offsetLeft+canvas.offsetLeft+p.left*scale)+"px",
        top:(canvas.offsetTop+p.top*scale)+"px",
        width:Math.max(3,(p.right-p.left)*scale)+"px",
        height:Math.max(3,(p.bottom-p.top)*scale)+"px"
    });
    mark.hidden = false;
}
function move(p, explicit) {
    marker = p;
    const a = area(), y = p.page*a.stride+(a.stride-a.height)/2+p.top*a.height/info.height;
    if (explicit || y < desk.scrollTop || y > desk.scrollTop + desk.clientHeight - 24) {
        desk.scrollTop = y - desk.clientHeight * .36;
    }
    const x = p.left * a.width/info.width;
    if (x < desk.scrollLeft || x > desk.scrollLeft + desk.clientWidth - 40) desk.scrollLeft = x - desk.clientWidth/2;
    refresh();
    highlight();
}
function under(event) {
    const canvas = event.target;
    if (!(canvas instanceof HTMLCanvasElement) || !valid || shown?.revision !== revision) return;
    const box = canvas.getBoundingClientRect();
    const x = (event.clientX-box.left)*info.width/box.width, y = (event.clientY-box.top)*info.height/box.height;
    return p => p.page === Number(canvas.dataset.page) && x>=p.left && x<p.right && y>=p.top && y<p.bottom;
}
paper.onmousemove = event => {
    const contains = under(event);
    if (contains) event.target.style.cursor = !event.altKey && shown.links.some(contains) ? "pointer" : "text";
};
paper.onclick = event => {
    const contains = under(event);
    if (!contains) return;
    const link = !event.altKey && shown.links.find(contains);
    if (link) return move({page:link.to,left:link.x,right:link.x+12,top:link.y,bottom:link.y+12},true);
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
$("follow").onclick = () => {
    const button = $("follow"), enabled = button.getAttribute("aria-pressed") !== "true";
    button.setAttribute("aria-pressed",String(enabled));
    if (!enabled) marker = undefined;
    highlight();
    send({kind:"follow",enabled});
};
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
            if (valid && revision === msg.revision) move(msg.placement,msg.explicit);
            break;
        case "frame": frame(msg); break;
        case "refresh": reset = true; requested = undefined; refresh(); break;
        case "error":
        case "editing":
            valid = false;
            marker = undefined;
            mark.hidden = true;
            $("pdf").disabled = true;
            status.className = msg.kind;
            status.textContent = msg.message || t("組版中…","Typesetting…");
            if (msg.kind === "error" && shown) status.textContent += t("（前の紙面を表示中）"," (showing previous pages)");
            break;
    }
});
send({kind:"ready"});
