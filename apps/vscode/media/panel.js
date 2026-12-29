import { typing } from "./typing.js";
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
// Retain decoded figures only while visible. Do not let an earlier frame
// or a replaced file repaint a newer page.
let figures = new Map(), figureError, figureEpoch = 0;
function visibleFigures() {
    const wanted = new Set();
    for (const page of shown.pages) {
        for (const item of page) if (item[0] === -4) wanted.add(item[5]);
    }
    for (const [name,bitmap] of figures) {
        if (!wanted.has(name)) {
            bitmap.close();
            figures.delete(name);
        }
    }
    figureError = undefined;
    const names = [...wanted].filter(name => !figures.has(name));
    if (names.length) send({kind:"figures",revision,serial:shown.frameId,names});
}

async function figure(msg) {
    const epoch = figureEpoch;
    const current = () => shown?.frameId === msg.serial && shown.revision === revision && epoch === figureEpoch;
    if (!current()) return;
    try {
        if (msg.error) throw Error(msg.error);
        const data = Uint8Array.from(atob(msg.data), c => c.charCodeAt(0));
        const bitmap = await createImageBitmap(new Blob([data]));
        if (!current()) {
            bitmap.close();
            return;
        }
        figures.get(msg.name)?.close();
        figures = new Map(figures).set(msg.name,bitmap);
        paint(area());
    } catch (error) {
        if (current()) {
            figureError = error.message;
            help();
        }
    }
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
    shown = {...info,...view,slides:undefined,revision,frameId:msg.serial,links:msg.links,text};
    visibleFigures();
    input.accepted(shown);
    const a = area();
    paint(a);
    if (valid) {
        help();
    }
    if (a.first !== view.first || a.end - a.first !== view.pages.length) refresh();
}
function paint(a) {
    draw(paper,input.visible(),a,figures);
    placeMark(a);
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
    input.redraw();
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

const mark = $("source-mark");
let anchor, expiry;
function placeMark(a) {
    const p = anchor;
    mark.hidden = !p || !valid || shown?.revision !== revision ||
        p.page < a.first || p.page >= a.end;
    if (mark.hidden) return;
    const gap = a.stride - a.height, scale = a.width / info.width;
    mark.style.left = gap + "px";
    mark.style.top = (gap + p.page*a.stride + p.top*scale - 1) + "px";
    mark.style.width = (a.width-4) + "px";
    mark.style.height = Math.max(4,(p.bottom-p.top)*scale + 2) + "px";
    mark.style.setProperty("--source-x",(p.left*scale-5)+"px");
    mark.style.setProperty("--source-width",Math.max(4,(p.right-p.left)*scale+2)+"px");
}
function move(p, source = false, automatic = false) {
    const a = area(), gap = a.stride - a.height;
    const y = p.page*a.stride+gap+p.top*a.height/info.height;
    // The first page request can still be in flight, including after a reflow.
    // Reserve the scroll range now so the browser won't clamp a jump to page 1.
    paper.style.height = a.total + "px";
    paper.style.width = (a.width+2*gap) + "px";
    clearTimeout(expiry);
    anchor = source ? p : undefined;
    mark.hidden = true;
    if (source) expiry = setTimeout(() => { anchor = undefined; mark.hidden = true; },2100);
    if (!automatic || y < desk.scrollTop+12 || y > desk.scrollTop+desk.clientHeight-35) {
        desk.scrollTop = y - desk.clientHeight * .36;
    }
    const x = gap + p.left * a.width/info.width;
    if (x < desk.scrollLeft || x > desk.scrollLeft + desk.clientWidth - 40) desk.scrollLeft = x - desk.clientWidth/2;
    refresh();
}
function under(event) {
    const hit = event.target.closest("[data-page]");
    const canvas = hit && paper.querySelector('canvas[data-page="'+hit.dataset.page+'"]');
    if (!(canvas instanceof HTMLCanvasElement) || (!valid && !editing) || !shown) return;
    const box = canvas.getBoundingClientRect();
    const x = (event.clientX-box.left)*info.width/box.width, y = (event.clientY-box.top)*info.height/box.height;
    return p => p.page === Number(canvas.dataset.page) && x>=p.left && x<p.right && y>=p.top && y<p.bottom;
}
$("book").onmousemove = event => {
    const contains = under(event);
    if (contains) event.target.style.cursor = !event.altKey && shown.links.some(contains) ? "pointer" : "text";
};
let editing = false, pending, token = 0, drag, point, selecting;
const input = typing({source:$("input"),desk,layer:$("paper-selection"),current:() => shown,
    paint:() => paint(area()),send,help,conflict});
function target(event) {
    const el = event.target.closest("[data-page]");
    if (!el || !shown) return;
    const page = Number(el.dataset.page);
    const rect = pageAt(page)?.getBoundingClientRect();
    if (!rect) return;
    const x = (event.clientX-rect.left)*shown.width/rect.width;
    const y = (event.clientY-rect.top)*shown.height/rect.height;
    const index = input.hit(page,x,y);
    if (index !== undefined) return {index,x};
}
$("book").onpointerdown = event => {
    if ($("input").readOnly || !editing || event.button || event.altKey || drag || event.target.closest(".handle")) return;
    event.preventDefault();
    const hit = target(event);
    if (!hit || pending) return;
    selecting = true;
    if (input.choose(hit.index,hit.x,event.shiftKey)) return;
    if (!valid || shown.revision !== revision || input.dirty()) return;
    point = hit;
    pending = ++token;
    send({kind:"begin",index:hit.index,revision,frameId:shown.frameId,token});
};
$("book").onpointermove = event => {
    if (!selecting || !event.buttons || pending) return;
    const hit = target(event);
    if (hit) input.choose(hit.index,hit.x,true);
};
window.addEventListener("pointerup", () => { selecting = false; });
$("book").onclick = event => {
    if ((editing && !event.altKey) || event.target.closest(".handle") || !window.getSelection().isCollapsed ||
        pending || input.dirty() || !valid) return;
    const contains = under(event);
    if (!contains) return;
    const link = !event.altKey && shown.links.find(contains);
    if (link) return move({page:link.to,left:link.x,top:link.y});
    const match = shown.map.entries.find(item => contains(item.placement));
    if (match) send({kind:"jump",revision,file:match.file || shown.map.file,...match.source});
};
const handles = document.createElement("div");
$("book").append(handles);
let texWarnings = "";
function help() {
    $("pdf").disabled = !valid || input.dirty() || !!pending;
    if (!valid || $("input").classList.contains("recovery")) return;
    if (figureError) { status.textContent = figureError; return; }
    status.textContent = editing
        ? t("本文をクリックして編集 · 青い移動ボタンをドラッグ · Alt＋クリックで原稿へ",
            "Click text to edit · Drag the blue handle to move a panel · Alt+click for source")
        : texWarnings + t("ドラッグで文字を選択 · クリックで原稿へ · リンク上では Alt＋クリック",
            "Drag to select · Click for source · Alt+click on links for source");
}
$("edit").onclick = () => {
    if (pending || input.dirty() || drag) return;
    if (editing) input.close(true);
    editing = !editing;
    $("book").classList.toggle("editing",editing);
    if (editing) {
        for (const font of ["YuMincho","YuBody","YuRoman3","YuRoman4","YuRoman5","YuRoman6","YuRoman7"]) {
            void document.fonts.load("16px "+font);
        }
    }
    window.getSelection().removeAllRanges();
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
    if (!valid || shown.revision !== revision || pending) return;
    for (const [index,p] of (shown.area?.panels || []).entries()) {
        const canvas = pageAt(p.page);
        if (!canvas || !p.source?.x || !p.source?.y) continue;
        const handle = document.createElement("button");
        handle.className = "handle";
        handle.title = t("ドラッグで移動","Drag to move");
        handle.setAttribute("aria-label", handle.title);
        // A four-way arrow is missing from some default UI fonts.
        const icon = document.createElementNS("http://www.w3.org/2000/svg","svg");
        icon.setAttribute("viewBox","0 0 24 24");
        icon.setAttribute("aria-hidden","true");
        const path = document.createElementNS(icon.namespaceURI,"path");
        path.setAttribute("d","M12 3v18 M3 12h18 M9 6l3-3 3 3 M9 18l3 3 3-3 M6 9l-3 3 3 3 M18 9l3 3-3 3");
        icon.append(path);
        handle.append(icon);
        const scale = align(handle,canvas,p.x,p.y);
        handle.onpointerdown = e => {
            if (e.button || input.dirty() || drag || pending) return;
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
function openRun(msg) {
    if (msg.token !== pending) return;
    pending = undefined;
    if (!valid || msg.revision !== revision) return;
    input.open(msg);
    input.choose(point.index,point.x,false);
    help();
}
function conflict(text) {
    const el = $("input");
    if (text) {
        el.value = text;
        el.classList.add("recovery");
        el.readOnly = true;
        el.focus();
        el.select();
    }
    status.textContent = t("原稿が変わったため反映できません。未反映の文字をコピーし、Esc で戻ってください。",
        "The source changed. Copy any unsent text and press Escape to return.");
}
$("input").addEventListener("keydown",e => {
    if (e.key !== "Escape" || !e.target.readOnly) return;
    e.target.readOnly = false;
    e.target.value = "";
    e.target.classList.remove("recovery");
    help();
});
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
        case "spelling":
            remember(msg.paths);
            input.reflow(msg);
            status.textContent = t("式・コマンドの編集中 · Esc で閉じる","Editing source on page · Escape to close");
            break;
        case "edited":
            if (input.acknowledge(msg)) break;
            if (pending !== msg.token) break;
            pending = undefined;
            editLayer();
            help();
            if (!msg.ok) status.textContent = t("この位置は編集できません。Alt＋クリックで原稿へ",
                "This position cannot be edited. Alt+click for source.");
            break;
        case "book": {
            anchor = undefined;
            mark.hidden = true;
            const warnings = [];
            if (msg.pending) warnings.push(t("変換保留 "+msg.pending+" 件","Pending blocks: "+msg.pending));
            if (msg.raw) warnings.push(t("未変換の数式 "+msg.raw+" 件","Unconverted formulas: "+msg.raw));
            if (msg.literalCommands) warnings.push(t("本文に残った TeX 命令 "+msg.literalCommands+" 件",
                "Unconverted TeX commands in text: "+msg.literalCommands));
            texWarnings = warnings.length ? warnings.join(t("、",", ")) + "  ·  " : "";
            revision = msg.revision;
            info = msg.info;
            valid = true;
            status.className = "";
            // Reusing the visible pages skips frame(), including its footer refresh.
            if (shown?.revision === revision) help();
            refresh();
            break;
        }
        case "cursor":
            if (valid && revision === msg.revision) move(msg.placement,true,msg.automatic);
            break;
        case "frame": frame(msg); break;
        case "figure": void figure(msg); break;
        case "figureChanged":
            figureEpoch++;
            figures.get(msg.name)?.close();
            figures = new Map(figures);
            figures.delete(msg.name);
            if (shown && revision === shown.revision) {
                visibleFigures();
                paint(area());
                help();
            }
            break;
        case "refresh": reset = true; requested = undefined; refresh(); break;
        case "error":
        case "editing":
            valid = false;
            mark.hidden = true;
            drag?.(false);
            handles.replaceChildren();
            $("pdf").disabled = true;
            status.className = msg.kind;
            status.textContent = msg.message || t("組版中…","Typesetting…");
            if (msg.kind === "editing" && !msg.fromPaper) input.interrupt();
            if (msg.kind === "error" && shown) status.textContent += t("（前の紙面を表示中）"," (showing previous pages)");
            break;
    }
});
send({kind:"ready"});
