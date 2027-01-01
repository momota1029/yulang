// A local single-file build supplies blob URLs for these same assets.
const asset = name => globalThis.yumarkFiles?.[name] ?? name;

// Before the first manuscript a worker produces just one message, either
// ready or a boot error. Keep it until the selected draft has been restored.
function prepare() {
    const pending = {};
    try {
        const owner = pending.owner = new Worker(asset("./worker.js"));
        owner.onmessage = e => { pending.first = e; };
        owner.onerror = e => { pending.error = e; };
        owner.postMessage({blobs: globalThis.yumarkBlobs});
    } catch (e) {
        pending.error = e;
    }
    return pending;
}

async function loadEditor() {
    const moduleName = "yumark_editor_wasm_bg.wasm";
    const module = globalThis.yumarkBlobs?.[moduleName];
    const [editor, engine] = await Promise.all([
        import(asset("./yumark_editor_wasm.js")),
        module instanceof WebAssembly.Module ? module : fetch(asset(moduleName)),
    ]);
    await editor.default({module_or_path: engine});
    return editor;
}

let initial = prepare();
const [{ draw, remember, region }, { archive, filenames }, { inspection }, { display, text: t }, { paperEditor }, { navigation }, { paperMotion }, { paperSurface }, { draft }, editor] = await Promise.all([
    import(asset("./paper.js")), import(asset("./archive.js")), import(asset("./inspect.js")), import(asset("./display.js")),
    import(asset("./paper-edit.js")), import(asset("./slides.js")), import(asset("./paper-motion.js")), import(asset("./paper-draft.js")),
    import(asset("./colors.js")), loadEditor(),
]).catch(error => {
    initial.owner?.terminate();
    throw error;
});

const $ = id => document.getElementById(id);
const source = $("source"), mirror = $("mirror"), desk = $("desk"), state = $("state");
const files = Object.create(null), tabs = new Map();
const {surface, project} = paperSurface(editor.Surface, files);
let positions, manuscript;
let file, worker, timer, watchdog, onEdit, busy = false, ready = false, composing = false;
let frame, zoom, revision = 0, requested = 0, displayed = -1, started;
const slides = navigation(t, paint);
const testing = new URLSearchParams(location.search).has("measure");

const bibliography = path => /\.(bib|toml)$/i.test(path);
const names = inspection(source, $("names"), query => {
    if (!ready || !worker || composing || !file?.endsWith(".yu")) return false;
    const sources = Object.fromEntries(Object.entries(files).filter(([path]) =>
        query.attachments ? bibliography(path) : path.endsWith(".yu")));
    worker.postMessage({revision, query: {...query, file, sources}});
    return true;
}, go, textRect, t);

// Keep the worker's accepted frame intact as a base for future patches.
let provisional, settle = 0;
const current = () => provisional ?? (displayed === revision ? frame : undefined);
const editing = paperEditor({
    source, desk, button: $("paper-edit"), layer: $("paper-selection"), active: () => file,
    current, go, update, motion: paperMotion(surface),
});

function status(text, kind = "") {
    state.textContent = state.title = text;
    state.dataset.kind = kind;
}

function position() {
    const lines = source.value.slice(0, source.selectionStart).split("\n");
    const column = lines.at(-1).length + 1;
    $("position").textContent = t(lines.length + " 行　" + column + " 列", "Ln " + lines.length + ", Col " + column);
}

// Display the new text immediately. Color just the active manuscript
// after a pause, once the worker has handled the pending layout.
let colorTimer, lastColors;
function requestColors() {
    clearTimeout(colorTimer);
    colorTimer = setTimeout(() => {
        if (!busy && !composing && ready && (file?.endsWith(".yu") || bibliography(file))) {
            worker.postMessage({revision, highlight: {file, text: source.value}});
        }
    }, 180);
}

function highlight(spans) {
    const value = source.value;
    if (!spans) {
        requestColors();
        if (file.endsWith(".yu")) spans = draft(value, lastColors);
    } else if (file.endsWith(".yu")) {
        lastColors = {source: value, spans};
    }
    const result = document.createDocumentFragment();
    let end = 0;
    for (const [start, stop, kind] of spans ?? []) {
        const node = document.createElement("span");
        node.className = kind + " tok-" + kind;
        node.textContent = value.slice(start, stop);
        result.append(value.slice(end, start), node);
        end = stop;
    }
    result.append(value.slice(end) + "\n");
    mirror.replaceChildren(result);
    mirror.scrollTop = source.scrollTop;
    names.place();
    position();
}

function select(name) {
    if (name === file) return;
    editing.reset();
    names.hide();
    if (file) positions.set(file, [source.selectionStart, source.selectionEnd, source.scrollTop]);
    file = name;
    lastColors = undefined;
    for (const [key, tab] of tabs) tab.setAttribute("aria-pressed", String(key === file));
    $("filename").textContent = $("filename").title = name;
    revealFile();
    source.value = files[name];
    const [a, b, top] = positions.get(name) || [0, 0, 0];
    source.setSelectionRange(a, b);
    source.scrollTop = top;
    highlight();
}

// The mirror wraps just like the textarea. Its last newline gives an
// empty final line a position even when the document ends in a command.
function textRect(offset) {
    const walker = document.createTreeWalker(mirror, NodeFilter.SHOW_TEXT);
    for (let node; (node = walker.nextNode()); offset -= node.length) {
        if (offset >= node.length) continue;
        const probe = document.createRange();
        probe.setStart(node, offset);
        probe.collapse(true);
        const rect = probe.getBoundingClientRect();
        return rect.height ? rect : undefined;
    }
}

function go(name, range) {
    if (!tabs.has(name)) return;
    select(name);
    // Spans are offsets in the UTF-8 original, not textarea indices.
    const bytes = new TextEncoder().encode(files[name]);
    const index = byte => new TextDecoder().decode(bytes.subarray(0, byte)).length;
    source.focus({preventScroll: true});
    source.setSelectionRange(index(range.start), index(range.end));
    const rect = textRect(source.selectionStart);
    if (rect) source.scrollTop += rect.top - source.getBoundingClientRect().top - source.clientHeight / 3;
    position();
}

function viewport() {
    return {...slides.position(), top: desk.scrollTop, width: desk.clientWidth, height: desk.clientHeight, zoom};
}

function matches(view, area) {
    return view.first === area.first && view.first + view.pages.length === area.end;
}

// At most one scroll request in flight. Coalesce jumps and zoom changes
// against the current viewport, independent of the compilation watchdog.
let scrolling = false, stride, awaitingPaint = false;
function requestView() {
    if (!frame || !ready || scrolling || matches(frame, region(frame, viewport()))) return;
    scrolling = true;
    worker.postMessage({revision: displayed, viewport: viewport()});
}

function paint() {
    if (!frame) return;
    const area = region(frame, viewport());
    // A jump across groups needs fresh drawing commands. Keep the last
    // paper until they arrive, without mapping clicks to an obsolete page.
    const waiting = area.active !== undefined && !matches(frame, area);
    $("paper").inert = waiting;
    if (waiting) {
        requestView();
        return;
    }
    const anchor = stride && desk.scrollTop / stride;
    $("zoom").textContent = area.percent + "%";
    draw($("paper"), provisional ?? frame, area);
    if (area.active === undefined && stride && stride !== area.stride) desk.scrollTop = anchor * area.stride;
    stride = area.stride;
    editing.paint();
    if (provisional) {
        if (testing) dispatchEvent(new CustomEvent("projected", {detail: provisional}));
        return;
    }
    if (testing) dispatchEvent(new CustomEvent("view", {detail: frame}));
    requestView();
    if (!awaitingPaint || !matches(frame, region(frame, viewport()))) return;
    awaitingPaint = false;
    const id = displayed;
    requestAnimationFrame(() => requestAnimationFrame(() => {
        if (id !== revision) return;
        const elapsed = performance.now() - started;
        $("time").textContent = t("表示まで ", "Rendered in ") + Math.round(elapsed) + " ms";
        if (testing) dispatchEvent(new CustomEvent("painted", {detail: {frame, elapsed}}));
    }));
}
desk.addEventListener("scroll", requestView);

$("paper").onclick = event => {
    const frame = current();
    if (!frame || !(event.target instanceof HTMLCanvasElement)) return;
    const canvas = event.target;
    const r = canvas.getBoundingClientRect();
    const x = (event.clientX - r.left) * frame.width / r.width;
    const y = (event.clientY - r.top) * frame.height / r.height;
    const hit = frame.map.entries[surface(frame).hit(+canvas.dataset.page, x, y)];
    if (hit && !editing.click(frame, hit, x, event.shiftKey)) go(hit.file || frame.map.file, hit.source);
};

function adjust(step) {
    if (!frame) return;
    zoom = Math.min(2.5, Math.max(.25, (zoom || parseFloat($("zoom").textContent) / 100) + step));
    paint();
}
$("plus").onclick = () => adjust(.15);
$("minus").onclick = () => adjust(-.15);
$("fit").onclick = () => { zoom = undefined; paint(); };
new ResizeObserver(paint).observe(desk);

// A download belongs to a revision acknowledged by this worker. Revoke
// access as soon as the draft diverges, even while composing an IME edit.
const pdf = $("pdf"), dialog = $("document");
let documentURL, exportTimer, fallbackFont;
function invalidatePDF() {
    clearTimeout(exportTimer);
    pdf.textContent = "PDF";
    pdf.disabled = true;
    dialog.close();
    $("viewer").removeAttribute("src");
    $("download").removeAttribute("href");
    if (documentURL) URL.revokeObjectURL(documentURL);
    documentURL = undefined;
}

function pages(count) {
    return t("全 " + count + " 頁", count + (count === 1 ? " page" : " pages"));
}

function showPDF() {
    $("pdf-pages").textContent = pages(frame.pdfCount ?? frame.count);
    $("download").href = documentURL;
    const fallback = navigator.pdfViewerEnabled === false;
    $("no-viewer").hidden = !fallback;
    $("viewer").hidden = fallback;
    if (!fallback) $("viewer").src = documentURL;
    dialog.showModal();
}
$("close").onclick = () => dialog.close();
pdf.onclick = () => {
    if (busy || displayed !== revision || !worker || !ready) return;
    if (documentURL) return showPDF();
    pdf.disabled = true;
    pdf.textContent = t("PDF 作成中", "Creating PDF");
    exportTimer = setTimeout(() => fail(t("PDF の作成が 30 秒を超えたため停止", "PDF export timed out after 30 seconds."), true), 30000);
    worker.postMessage({revision, pdf: true});
};

function fail(message, fatal, site) {
    if (provisional) {
        provisional = undefined;
        paint();
    }
    invalidatePDF();
    clearTimeout(watchdog);
    busy = false;
    if (fatal) {
        scrolling = false;
        worker?.terminate();
        worker = null;
        ready = false;
    }
    $("run").textContent = fatal ? t("再起動", "Restart") : t("再組版", "Typeset");
    const error = $("error");
    error.textContent = message;
    if (site && tabs.has(site.file)) {
        const target = document.createElement("button");
        const id = revision;
        target.type = "button";
        target.textContent = t(site.file + " の " + site.line + " 行目へ", site.file + ", line " + site.line);
        target.onclick = () => {
            if (revision === id && !error.hidden) go(site.file, site);
        };
        error.prepend(target, "  ");
    }
    error.hidden = false;
    $("empty").hidden = true;
    status(frame ? t("エラー · 前の紙面を表示中", "Error · Showing previous pages") : t("組版エラー", "Typesetting error"), "error");
    $("time").textContent = "";
    $("info").textContent = t("原稿を修正して再組版", "Edit the manuscript and try again");
    if (fatal && requested !== revision && !composing) { requested = revision; schedule(); }
}

function send() {
    clearTimeout(timer);
    if (busy || composing && !editing.preediting()) return;
    if (!worker) { start(); return; }
    if (!ready) return;
    busy = true;
    requested = revision;
    // The draft and downloads only ever see committed input. Give a
    // temporary copy of this file to the compositor during paper edits.
    const book = composing ? {...files, [file]: source.value} : files;
    worker.postMessage({revision, files: book, preedit: Boolean(composing), viewport: viewport(),
        full: !frame, spelling: editing.spelling(),
        english: (manuscript?.lang ?? document.documentElement.lang) === "en", reset: testing && document.body.hasAttribute("data-reset")});
    status(t("組版中", "Typesetting"), "busy");
    $("run").textContent = t("停止", "Stop");
    watchdog = setTimeout(() => fail(t("組版が 15 秒を超えたため停止", "Typesetting timed out after 15 seconds."), true), 15000);
}

function schedule() {
    clearTimeout(timer);
    // Collapse events from the same task (notably compositionend + input).
    // While busy, the reply itself releases the newest pending revision.
    if (!busy && (!composing || editing.preediting())) timer = setTimeout(send, Math.max(0, settle - performance.now()));
}

function splice(previous, {start, end, items}) {
    if (start === end && !items.length) return previous;
    return previous.slice(0, start).concat(items, previous.slice(end));
}

function applyPatch(previous, {entries, pages, ...info}) {
    return {...info,
        pages: pages.map((change, i) => splice(previous.pages[i], change)),
        map: {file: previous.map.file, entries: splice(previous.map.entries, entries)},
    };
}

function start({owner, first, error} = prepare()) {
    ready = false;
    status(t("準備中", "Preparing"), "busy");
    worker = owner;
    const failed = e => {
        if (worker === owner) fail(e.message || t("Worker の起動に失敗", "Worker failed to start"), true);
    };
    if (error) return failed(error);
    worker.onerror = failed;
    worker.onmessage = ({data}) => {
        if (worker !== owner) return;
        if (data.query !== undefined) {
            if (data.revision === revision && data.file === file) names.receive(data.query, data.answer);
            return;
        }
        if (data.tokens) {
            if (data.revision === revision && data.file === file) highlight(data.tokens);
            return;
        }
        if (data.pdf || data.exportError) {
            if (data.fatal) { fail(data.exportError, true); return; }
            if (data.revision !== revision || displayed !== revision) return;
            clearTimeout(exportTimer);
            pdf.textContent = "PDF";
            pdf.disabled = false;
            if (data.exportError) {
                $("error").textContent = t("PDF の作成に失敗　", "PDF export failed. ") + data.exportError;
                $("error").hidden = false;
                return;
            }
            documentURL = URL.createObjectURL(new Blob([data.pdf], {type: "application/pdf"}));
            showPDF();
            return;
        }
        if (data.ready) {
            if (data.editorVersion !== editor.editor_version()) {
                fail(t("紙面編集と組版の版が異なるため、画面を再読み込みしてね", "Editor version mismatch. Reload the page."), true);
                return;
            }
            // The viewport depends on the desk, not the editor's font metrics.
            // Overlap layout with synchronous FontFace validation. The worker's
            // reply cannot run until this handler has installed the exact faces.
            ready = true;
            send();
            // Reuse the compositor's exact fonts for IME composition.
            // YuBody also supplies the source editor's Japanese fallback.
            if (!fallbackFont) {
                fallbackFont = new FontFace("YuBody", data.heading);
                document.fonts.add(fallbackFont);
                document.fonts.add(new FontFace("YuMincho", data.body));
                for (const [i, bytes] of (data.roman ?? []).entries()) {
                    document.fonts.add(new FontFace("YuRoman" + (3 + i), bytes));
                }
            }
            return;
        }
        // Future frames from this worker may refer to an outline first
        // supplied with a frame superseded during the build.
        if (data.paths) remember(data.paths);
        if (data.fatal) {
            const font = data.missingFont;
            fail(font ? t("Error: " + font + " を読み込めない", data.error) : data.error, true);
            return;
        }
        if (data.scroll) {
            if (data.revision !== displayed) return;
            scrolling = false;
            if (data.error) { fail(data.error, true); return; }
            if (matches(data.frame, region(frame, viewport()))) {
                frame = data.frame;
                paint();
            } else requestView();
            return;
        }
        clearTimeout(watchdog);
        busy = false;
        $("run").textContent = t("再組版", "Typeset");
        if (data.revision !== revision) {
            schedule();
            return;
        }
        if (composing && data.error) {
            status(t("変換中", "Composing"));
            return;
        }
        requestColors();
        if (data.error) { fail(data.error, false, data.site); return; }
        if (data.base !== undefined && data.base !== displayed) {
            fail(t("差分の基準と表示中の原稿が一致しない", "The preview and the edited version are out of sync."), true);
            return;
        }
        provisional = undefined;
        frame = data.base === undefined ? data.frame : applyPatch(frame, data.frame);
        displayed = data.revision;
        worker.postMessage({accept: displayed});
        pdf.disabled = Boolean(composing || frame.draft);
        scrolling = false;
        $("empty").hidden = $("error").hidden = true;
        slides.sync(frame.slides);
        $("count").textContent = frame.slides?.length ? "" : pages(frame.count);
        const n = frame.paragraphs;
        const reused = n + (n === 1 ? " paragraph" : " paragraphs");
        $("info").textContent = frame.draft ? t("コマンドを離れると実行", "Leave the command to run it") :
            frame.revealed ? t("原稿の表記で再配置", "Reflowed with source spelling") :
            frame.canonicalReused && !editing.spelling() ? t("紙面を再利用", "Restored page") :
            frame.reused && !n ? t("コンパイル済みのコードを再利用", "Reused compiled code") :
            frame.reused ? t("コードと " + n + " 段落を再利用", "Reused code and " + reused) :
            n ? t(n + " 段落を再利用", "Reused " + reused) : t("紙面をクリックして原稿へ", "Click the page to find its source");
        awaitingPaint = true;
        paint();
        if (composing) status(t("変換中", "Composing"));
        else if (frame.draft) status(t("コマンド編集中", "Editing command"));
        else status(t("組版済み", "Ready"));
    };
    if (first) worker.onmessage(first);
}

function update(local) {
    provisional = local;
    settle = local ? performance.now() + 65 : 0;
    names.hide();
    $("error").hidden = true;
    invalidatePDF();
    started = performance.now();
    revision++;
    if (local) paint();
    status(t("編集中", "Editing"), "busy");
    schedule();
}
let highlightTimer;
source.oninput = () => {
    const previous = composing ? composing.previous : files[file];
    const book = current();
    editing.input(previous);
    // Reflect this keystroke on paper before copying it to the manuscript
    // set or requesting highlighting, persistence or a full build.
    const local = book && editing.enabled() && project(book, file, previous,
        source.value, source.selectionEnd, editing.spelling(), editing.cursor());
    update(local || undefined);
    if (composing) composing.previous = source.value;
    else {
        files[file] = source.value;
        onEdit();
    }
    // A multiline paste may fire many input events in one task. Rebuild
    // the mirror once, after dispatching the latest revision to the worker.
    clearTimeout(highlightTimer);
    highlightTimer = setTimeout(highlight, 0);
};
source.addEventListener("compositionstart", () => {
    composing = {previous: source.value};
    invalidatePDF();
});
source.addEventListener("compositionend", () => {
    if (!composing) return;
    // End may precede or follow the last input. Also invalidate in-flight
    // preedits on cancellation, even if the committed text did not change.
    if (source.value !== composing.previous) editing.input(composing.previous);
    composing = false;
    if (files[file] !== source.value) {
        files[file] = source.value;
        onEdit();
    }
    update();
});
source.onscroll = () => {
    mirror.scrollTop = source.scrollTop;
    names.place();
};
source.addEventListener("selectionchange", position);
$("run").onclick = () => {
    if (busy) {
        clearTimeout(timer);
        requested = revision;
        fail(t("組版を停止", "Typesetting stopped"), true);
    } else {
        update();
    }
};
source.onkeydown = event => {
    if ((event.ctrlKey || event.metaKey) && event.key === "Enter") {
        event.preventDefault();
        update();
    }
};

const fileList = document.querySelector("#files nav");
function revealFile() {
    if (!file || $("files").hidden) return;
    // Keep the selection visible without scrolling the outer Playground.
    const tab = tabs.get(file).getBoundingClientRect();
    const list = fileList.getBoundingClientRect();
    fileList.scrollBy(Math.min(0, tab.left - list.left) + Math.max(0, tab.right - list.right),
        Math.min(0, tab.top - list.top) + Math.max(0, tab.bottom - list.bottom));
}
$("toggle-files").onclick = () => {
    const sidebar = $("files");
    sidebar.hidden = !sidebar.hidden;
    $("toggle-files").setAttribute("aria-expanded", String(!sidebar.hidden));
    revealFile();
};
// Browser/user styles can give form controls and preformatted text
// different fonts. Match the actual caret metrics, including text spacing.
// A user !important rule can still win. Prefer native text to a displaced
// highlighted copy in that case.
function alignText() {
    const actual = getComputedStyle(source), copy = getComputedStyle(mirror);
    const metrics = ["font-family", "font-size", "font-weight", "font-style", "font-stretch",
        "font-variant", "font-feature-settings", "font-variation-settings", "font-kerning",
        "line-height", "letter-spacing", "word-spacing", "tab-size", "text-rendering",
        "text-indent", "text-transform", "text-align", "padding"];
    const changes = metrics.filter(key => actual.getPropertyValue(key) !== copy.getPropertyValue(key))
        .map(key => [key, actual.getPropertyValue(key)]);
    for (const [key, value] of changes) mirror.style.setProperty(key, value, "important");
    $("editor").classList.toggle("native-text",
        changes.some(([key, value]) => copy.getPropertyValue(key) !== value));
    mirror.scrollTop = source.scrollTop;
    names.place();
}
new ResizeObserver(alignText).observe(source);
source.addEventListener("focus", alignText);
document.fonts.addEventListener("loadingdone", alignText);
new ResizeObserver(revealFile).observe(fileList);

// Arrow keys move between file names. Enter opens the focused file,
// matching the heading tabs without moving the caret on the way.
fileList.onkeydown = event => {
    const button = event.target;
    const next = {
        ArrowUp: button.previousElementSibling,
        ArrowLeft: button.previousElementSibling,
        ArrowDown: button.nextElementSibling,
        ArrowRight: button.nextElementSibling,
        Home: fileList.firstElementChild,
        End: fileList.lastElementChild,
    }[event.key];
    if (!next) return;
    event.preventDefault();
    next.focus();
};

function addTab(name) {
    const tab = document.createElement("button");
    tab.textContent = name;
    tab.title = name;
    tab.onclick = () => {
        select(name);
        source.focus({preventScroll: true});
    };
    tabs.set(name, tab);
    fileList.append(tab);
}

function addFile(name, text, atEnd = false) {
    if (!tabs.has(name)) addTab(name);
    files[name] = text;
    if (file === name) file = undefined;
    positions.delete(name);
    select(name);
    if (atEnd) source.setSelectionRange(text.length, text.length);
    source.focus({preventScroll: true});
    update();
}

try {
    const projectId = !globalThis.yumarkFiles && new URLSearchParams(location.search).get("project");
    manuscript = projectId ? await (await import("./projects/editor.js")).openProject(projectId) : null;
    const samples = {ja: {}, en: {}};
    if (!manuscript) await Promise.all(Object.entries(samples).flatMap(([lang, book]) =>
        filenames.map(async name => {
            const response = await fetch(asset(lang === "ja" ? name : "en/" + name));
            if (!response.ok) throw Error(t(name + " を読み込めない", "Cannot load " + name));
            book[name] = (await response.text()).replace(/\r\n?/g, "\n");
        })
    ));
    for (const name of filenames) addTab(name);
    source.disabled = $("run").disabled = $("paper-edit").disabled = false;
    const drafts = archive(files, () => file, (book, imported) => {
        for (const [name, tab] of tabs) {
            if (Object.hasOwn(book.files, name)) continue;
            delete files[name];
            tabs.delete(name);
            tab.remove();
        }
        for (const name of Object.keys(book.files)) if (!tabs.has(name)) addTab(name);
        Object.assign(files, book.files);
        if (imported) positions.clear();
        file = undefined;
        select(book.active);
        if (onEdit) update();
    }, samples, addFile, manuscript);
    const selections = {ja: new Map(), en: new Map()};
    display(language => {
        // Invalidate the entire previous proof, including late worker replies.
        // The worker and fonts survive a switch. A theme change never comes here.
        if (file) positions.set(file, [source.selectionStart, source.selectionEnd, source.scrollTop]);
        positions = selections[language];
        slides.sync();
        frame = provisional = stride = undefined;
        displayed = -1;
        awaitingPaint = scrolling = composing = false;
        $("paper").replaceChildren();
        $("paper").removeAttribute("style");
        desk.scrollTo(0, 0);
        $("count").textContent = $("time").textContent = $("zoom").textContent = "";
        $("info").textContent = "Wasm";
        $("run").textContent = busy ? t("停止", "Stop") : t("再組版", "Typeset");
        drafts.switchTo(language);
    }, manuscript);
    onEdit = drafts.edit;
    started = performance.now();
    start(initial);
} catch (e) {
    if (initial.owner !== worker) initial.owner?.terminate();
    fail(String(e), true);
} finally {
    initial = undefined;
}
