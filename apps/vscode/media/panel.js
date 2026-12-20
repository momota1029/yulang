import { draw, region, remember } from "../../../web/playground/preview/paper.js";

const host = acquireVsCodeApi();
const $ = id => document.getElementById(id);
const desk = $("desk"), paper = $("paper"), selection = $("selection"), status = document.querySelector("footer");
const t = (ja,en) => document.documentElement.lang === "ja" ? ja : en;
const send = message => host.postMessage(message);
let info, revision, shown, zoom, serial = 0, requested, valid = false, reset = true;
function area() {
    // Use the continuous page view for every overlay of a presentation.
    return region({...info,slides:undefined}, {width:desk.clientWidth,height:desk.clientHeight,top:desk.scrollTop,zoom});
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
    shown = {...info,...view,revision,frameId:msg.serial,links:msg.links,text};
    const a = area();
    paint(a);
    if (valid) {
        help();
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
    editLayer();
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
    if (event.target.closest(".replace,.handle") || !window.getSelection().isCollapsed || draft || pending) return;
    const contains = under(event);
    if (!contains) return;
    if (editing && !event.altKey) {
        const index = shown.map.entries.findIndex(e => e.kind === "literal" && contains(e.placement));
        if (index < 0) {
            status.textContent = t("この部分は自動生成。Alt＋クリックで原稿へ","Generated content. Alt+click to show its source.");
            return;
        }
        const p = shown.map.entries[index].placement;
        const right = contains({...p,left:(p.left+p.right)/2});
        pending = ++token;
        send({kind:"begin",index,right,revision,frameId:shown.frameId,token});
        return;
    }
    const link = !event.altKey && shown.links.find(contains);
    if (link) return move({page:link.to,left:link.x,top:link.y});
    const match = shown.map.entries.find(item => contains(item.placement));
    if (match) send({kind:"jump",revision,file:match.file || shown.map.file,...match.source});
};
let editing = false, draft, pending, token = 0, drag;
const handles = document.createElement("div");
$("book").append(handles);
function help() {
    $("pdf").disabled = !valid || !!draft || !!pending;
    if (!valid || draft) return;
    status.textContent = editing
        ? t("本文をクリックして編集 · 枠の ✥ をドラッグして移動 · Alt＋クリックで原稿へ",
            "Click text to edit · Drag ✥ to move a panel · Alt+click for source")
        : t("ドラッグで文字を選択 · クリックで原稿へ · リンク上では Alt＋クリック",
            "Drag to select · Click for source · Alt+click on links for source");
}
$("edit").onclick = () => {
    if (pending || draft || drag) return;
    editing = !editing;
    $("edit").setAttribute("aria-pressed", String(editing));
    editLayer();
    help();
};
function pageAt(page) { return paper.querySelector('canvas[data-page="'+page+'"]'); }
function align(el, canvas, x, y) {
    const scale = canvas.getBoundingClientRect().width / shown.width;
    el.style.left = parseFloat(canvas.style.left) + x*scale + "px";
    el.style.top = parseFloat(canvas.style.top) + y*scale + "px";
    return scale;
}
function editLayer() {
    if (drag) return;
    handles.replaceChildren();
    if (!editing || !shown) return;
    if (draft) {
        const {el,box:p} = draft;
        const canvas = pageAt(p.page);
        if (!canvas) return;
        const scale = align(el,canvas,p.left,p.top);
        el.style.fontSize = Math.max(12, (p.bottom-p.top)*scale)+"px";
        el.style.width = Math.min(shown.width-p.left,Math.max(120,p.right-p.left+10))*scale+"px";
        el.style.height = "auto";
        el.style.height = el.scrollHeight+2+"px";
        return;
    }
    if (!valid || shown.revision !== revision || pending) return;
    for (const [index,p] of (shown.area?.panels || []).entries()) {
        const canvas = pageAt(p.page);
        if (!canvas || !p.source?.x || !p.source?.y) continue;
        const handle = document.createElement("button");
        handle.className = "handle";
        handle.title = t("ドラッグで移動","Drag to move");
        handle.textContent = "✥";
        const scale = align(handle,canvas,p.x,p.y);
        handle.onpointerdown = e => {
            if (e.button || draft || drag || pending) return;
            e.preventDefault();
            handle.setPointerCapture(e.pointerId);
            const ghost = document.createElement("canvas");
            ghost.className = "ghost";
            const pixel = canvas.width / shown.width;
            ghost.width = p.width * pixel;
            ghost.height = p.height * pixel;
            ghost.style.width = p.width*scale+"px";
            ghost.style.height = p.height*scale+"px";
            ghost.getContext("2d").drawImage(canvas,p.x*pixel,p.y*pixel,ghost.width,ghost.height,0,0,ghost.width,ghost.height);
            handles.prepend(ghost);
            let x = p.x, y = p.y;
            align(ghost,canvas,x,y);
            handle.onpointermove = event => {
                x = Math.max(0, Math.min(shown.width-p.width, p.x+Math.round((event.clientX-e.clientX)/scale)));
                y = Math.max(0, Math.min(shown.height-p.height, p.y+Math.round((event.clientY-e.clientY)/scale)));
                align(ghost,canvas,x,y);
                align(handle,canvas,x,y);
            };
            drag = commit => {
                drag = handle.onpointermove = handle.onpointerup = handle.onlostpointercapture = null;
                if (commit && (x !== p.x || y !== p.y)) {
                    pending = ++token;
                    send({kind:"place",revision,token,index,x,y});
                }
                editLayer();
                help();
            };
            handle.onpointerup = () => drag(true);
            handle.onlostpointercapture = () => drag(false);
        };
        handles.append(handle);
    }
}
document.addEventListener("keydown", e => { if (e.key === "Escape") drag?.(false); });
function finish() {
    const el = draft.el;
    draft = undefined;
    el.onblur = null;
    el.remove();
    editLayer();
    help();
}
function openRun(msg) {
    if (msg.token !== pending) return;
    pending = undefined;
    if (!valid || msg.revision !== revision) return;
    const el = document.createElement("textarea");
    draft = {...msg,el};
    el.className = "replace";
    el.rows = 1;
    el.spellcheck = false;
    el.setAttribute("aria-label", t("紙面の本文","Page text"));
    el.value = msg.text;
    let composing = false;
    function apply() {
        if (pending || composing || !draft) return;
        if (el.value === msg.text) return finish();
        if (!valid || revision !== msg.revision) return conflict();
        el.readOnly = true;
        pending = msg.token;
        send({kind:"replace",token:msg.token,revision,text:el.value});
    }
    el.oncompositionstart = () => { composing = true; };
    el.oncompositionend = () => { composing = false; if (document.activeElement !== el) apply(); };
    el.onblur = apply;
    el.oninput = editLayer;
    el.onkeydown = e => {
        if (composing || e.isComposing || pending || e.keyCode === 229) return;
        if (e.key === "Escape") { e.preventDefault(); finish(); }
        if (e.key === "Enter" && !e.shiftKey) { e.preventDefault(); apply(); }
    };
    $("book").append(el);
    editLayer();
    $("pdf").disabled = true;
    el.focus({preventScroll:true});
    el.setSelectionRange(msg.caret,msg.caret);
    status.textContent = t("Enter で反映 · Shift＋Enter で改行 · Esc で取り消し",
        "Enter to apply · Shift+Enter for a line break · Esc to cancel");
}
function conflict() {
    if (draft) {
        draft.el.readOnly = false;
        draft.el.focus();
    }
    status.textContent = t("原稿の変更を反映できません。入力中の文字をコピーして Esc で閉じ、もう一度編集してください。",
        "The edit could not be applied. Copy any draft text, press Esc and edit the current page again.");
}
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
        case "draft": openRun(msg); break;
        case "edited":
            if (pending !== msg.token) break;
            pending = undefined;
            if (msg.ok && draft) finish();
            else {
                editLayer();
                help();
                if (!msg.ok) conflict();
            }
            break;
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
            drag?.(false);
            handles.replaceChildren();
            $("pdf").disabled = true;
            status.className = msg.kind;
            status.textContent = msg.message || t("組版中…","Typesetting…");
            if (draft && !pending) conflict();
            else if (msg.kind === "error" && shown) status.textContent += t("（前の紙面を表示中）"," (showing previous pages)");
            break;
    }
});
send({kind:"ready"});
