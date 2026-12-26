// The only children of a screen container are its nodes, in packet order.
// Patch paths therefore address the live DOM, even after earlier moves.
const statusLine = document.querySelector("[role=status]");
const alertBox = document.querySelector("aside");
const discard = document.querySelector("#discard");
const accepted = new WeakMap();
const drafts = new Map();
let busy, failed, timer, worker;
let revision = Number(root.dataset.revision);

function create(node) {
    const {kind, id, title, children} = node;
    let el;
    if (children) {
        el = element("section", kind);
        if (kind === "inbox") el.dataset.title = title;
        el.append(...children.map(create));
    } else if (kind === "button") {
        el = element("button", kind, title);
        el.disabled = root.hasAttribute("aria-busy");
    } else if (kind === "editor" && node.action) {
        el = element("textarea", kind);
        el.dataset.action = node.action;
        el.setAttribute("aria-label", id);
        accept(el, node.value);
    } else if (kind === "editor") {
        el = element("output", kind, node.value);
        el.setAttribute("aria-label", id);
    } else {
        el = element("p", kind, node.text);
    }
    if (id !== undefined) el.dataset.id = id;
    return el;
}

function accept(el, value) {
    accepted.set(el, value);
    // A native textarea owns the caret, undo stack and IME composition.
    // Replacing its value, even with a server echo, can reset those.
    if (!drafts.has(el) && el.value !== value) el.value = value;
}

function apply(patches) {
    let changedTabs = false;
    for (const {op, path, from, node} of patches) {
        const parent = path.slice(0, -1).reduce((el, i) => el.children[i], root);
        const old = parent.children[path.at(-1)];
        changedTabs ||= parent === root;
        if (op === "move") {
            const item = parent.children[from.at(-1)];
            const at = path.at(-1) + (from.at(-1) < path.at(-1) ? 1 : 0);
            const next = parent.children[at] ?? null;
            if (parent.moveBefore) parent.moveBefore(item, next);
            else parent.insertBefore(item, next);
        } else if (op === "remove") {
            old.remove();
        } else if (op === "insert") {
            parent.insertBefore(create(node), old ?? null);
        } else if (node.kind === "editor" && old instanceof HTMLTextAreaElement
                && old.dataset.id === node.id && old.dataset.action === node.action) {
            accept(old, node.value);
        } else if (node.kind === "button" && old.className === "button" && old.dataset.id === node.id) {
            old.textContent = node.title;
        } else {
            old.replaceWith(create(node));
        }
    }
    if (changedTabs) layout();
}

function error(message, editor) {
    failed = editor;
    alertBox.hidden = !message;
    alertBox.querySelector("span").textContent = message;
    discard.hidden = !editor;
}

function progress() {
    const pending = busy || drafts.size;
    if (root.hasAttribute("aria-busy") !== !!pending) {
        if (pending) root.setAttribute("aria-busy", "true");
        else root.removeAttribute("aria-busy");
        for (const button of root.querySelectorAll("button")) button.disabled = !!pending;
    }
    statusLine.textContent = failed ? "入力を確認" : busy ? "反映中" : pending ? "入力中" : "";
}

function draft(el, composing) {
    if (failed === el) error("");
    drafts.set(el, {el, composing, value: el.value});
    clearTimeout(timer);
    timer = setTimeout(() => {
        timer = undefined;
        flush();
    }, 100);
    progress();
}

// Never reinterpret a click on an older frame. Serialize edits and
// coalesce changes to a single editor while a request is in flight.
function flush() {
    progress();
    if (busy || failed || timer) return;
    for (const edit of drafts.values()) {
        if (!edit.el.isConnected) {
            drafts.delete(edit.el);
            error("編集欄がなくなったため、入力を反映できません。");
            continue;
        }
        if (edit.composing) return;
        return send(edit);
    }
    progress();
}

function send(event) {
    if (busy || (event.value === undefined && drafts.size)) return;
    busy = event;
    error("");
    progress();
    if (worker) dispatch();
    else {
        statusLine.textContent = "準備中";
        loadRuntime();
    }
}

function dispatch() {
    worker.postMessage({revision, id: busy.el.dataset.id, value: busy.value});
}

discard.onclick = () => {
    drafts.delete(failed);
    failed.value = accepted.get(failed);
    failed.focus();
    error("");
    flush();
};

function receive({data}) {
    if (data.fatal) return stop(data.fatal);
    if (data.ready) return dispatch();
    const request = busy;
    busy = undefined;
    const current = drafts.get(request.el) === request;
    if (data.error !== undefined) {
        error(data.error, current ? request.el : undefined);
    } else {
        if (data.revision !== revision + 1) return stop("画面の版が一致しません。");
        revision = data.revision;
        if (current) drafts.delete(request.el);
        apply(data.patches);
        // The app can normalize an edit to the previous value, producing
        // no patch at all for the submitted field.
        if (current) accept(request.el, accepted.get(request.el));
    }
    flush();
}

function stop(message) {
    clearTimeout(timer);
    worker?.terminate();
    // Preserve readable text, including the most recent local draft.
    root.removeAttribute("aria-busy");
    for (const el of root.querySelectorAll("textarea")) el.readOnly = true;
    for (const el of root.querySelectorAll("button")) el.disabled = true;
    statusLine.textContent = "停止";
    error(message);
}

function runtimeFailed() {
    // Keep the first event and any newer drafts until the user can
    // fetch both parts. No worker has committed a change yet.
    error("計算用ファイルを読み込めません。");
    statusLine.textContent = "未反映";
    const retry = element("button", "retry", "再試行");
    retry.onclick = () => {
        retry.remove();
        error("");
        statusLine.textContent = "準備中";
        loadRuntime();
    };
    alertBox.append(retry);
}

function boot(source, parts) {
    const inline = typeof source === "string";
    const url = inline ? URL.createObjectURL(new Blob([source], {type: "text/javascript"})) : source.url;
    try {
        worker = new Worker(url);
        worker.onerror = event => stop(event.message || "アプリを起動できません。");
        worker.onmessage = receive;
        worker.postMessage(parts);
    } catch (e) {
        stop(String(e));
    } finally {
        if (inline) URL.revokeObjectURL(url);
    }
}

for (const el of root.querySelectorAll("textarea")) {
    accepted.set(el, el.defaultValue);
    el.readOnly = false;
}
root.onclick = ({target}) => {
    if (target.matches("button")) send({el: target});
};
root.addEventListener("compositionstart", e => draft(e.target, true), true);
root.addEventListener("compositionend", e => draft(e.target, false), true);
root.addEventListener("input", e => draft(e.target, e.isComposing), true);

// A scrolling textarea otherwise prints only the visible lines.
addEventListener("beforeprint", () => {
    if (root.querySelector(".print-value")) return;
    for (const field of root.querySelectorAll("textarea")) {
        field.after(element("div", "print-value", field.value));
    }
});
addEventListener("afterprint", () => {
    for (const copy of root.querySelectorAll(".print-value")) copy.remove();
});
