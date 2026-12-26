// Keep the printed nodes and their SVG ids to restore any cell omitted
// by a later reply. A fresh worker already knows the initial form data.
const panel = document.querySelector("[data-paper-input]");
const fields = [...panel.querySelectorAll("input,textarea")];
const initial = fields.map(field => field.defaultValue.replace(/\r\n?/g, "\n"));
const base = fields.map(field => field.localName === "textarea"
    ? field.defaultValue : field.defaultValue + field.dataset.ending);
let sent = base, matchPreset;
const original = [...document.querySelectorAll("[data-paper-cell]")];
const reset = panel.querySelector("[data-reset]");
const retry = panel.querySelector("[data-retry]");
const status = panel.querySelector("[role=status]");
let visible = new Map();
let timer, worker, pending, running, loading = false, ready = false, ticket = 0;
const composing = new Set();
const reading = new Map();
const imported = new Map();
let waiting, readError = "";

function install(changes) {
    const incoming = new Map();
    const replacements = [];
    for (const [i, text] of changes) {
        if (!Number.isInteger(i) || !original[i] || typeof text !== "string" || incoming.has(i))
            throw Error("Invalid paper update");
        const last = visible.get(i);
        if (last && last.text === text) {
            incoming.set(i, last);
            continue;
        }
        // The renderer emits only escaped text, drawings and validated
        // formulas. Parse each complete cell off-document before committing.
        const template = document.createElement("template");
        template.innerHTML = text;
        const node = template.content.firstElementChild;
        if (!node || template.content.childNodes.length !== 1 ||
            node.localName !== original[i].localName ||
            node.namespaceURI !== original[i].namespaceURI ||
            node.hasAttribute("data-formula") !== original[i].hasAttribute("data-formula") ||
            node.querySelector("script,style,img,iframe,object,embed,foreignObject,link,meta"))
            throw Error("Unexpected paper cell");
        node.setAttribute("data-paper-cell", "");
        incoming.set(i, {node, text});
        replacements.push([last ? last.node : original[i], node]);
    }
    for (const [i, last] of visible)
        if (!incoming.has(i)) replacements.push([last.node, original[i]]);
    for (const [before, after] of replacements) before.replaceWith(after);
    visible = incoming;
}

function complete(message = "") {
    clearTimeout(waiting);
    panel.removeAttribute("aria-busy");
    status.removeAttribute("data-wait");
    status.textContent = message || readError;
}

function runtimeFailed() {
    const needed = pending || running?.ticket === ticket;
    worker?.terminate();
    worker = null;
    running = null;
    loading = ready = false;
    if (!needed || reset.hidden) return;
    complete("計算用ファイルを開けません。最後の紙面を表示しています。");
    retry.hidden = false;
}

function flush() {
    if (!pending || running || loading) return;
    if (!worker) {
        loading = true;
        loadRuntime();
    } else if (ready) {
        running = pending;
        pending = null;
        // Only one job runs at a time. Compare against the last message
        // actually sent, including rejected drafts and superseded results.
        const update = running.values.map((v, i) => sent[i] === v ? null : v);
        try {
            worker.postMessage(update);
            sent = running.values;
        } catch {
            runtimeFailed();
        }
    }
}

function boot(source, parts) {
    const inline = typeof source === "string";
    const url = inline ? URL.createObjectURL(new Blob([source], {type:"text/javascript"})) : source.url;
    try {
        const thread = new Worker(url);
        worker = thread;
        sent = base;
        thread.onerror = () => { if (worker === thread) runtimeFailed(); };
        thread.onmessage = ({data}) => {
            if (worker !== thread) return;
            if (data.fatal) return runtimeFailed();
            if (data.ready) {
                loading = false;
                ready = true;
            } else {
                if (running?.ticket === ticket) {
                    if (typeof data.error === "string") complete(data.error);
                    else {
                        try { install(data); complete(); }
                        catch { return runtimeFailed(); }
                    }
                }
                running = null;
            }
            flush();
        };
        thread.postMessage(parts);
    } catch {
        runtimeFailed();
    } finally {
        if (inline) URL.revokeObjectURL(url);
    }
}

// Browsers normalize the value of a textarea to LF. Keep the file's
// exact line endings while its displayed text is untouched.
function content(field, i) {
    const source = imported.get(field);
    if (source && source.value === field.value) return source.text;
    if (field.localName === "textarea" && field.value === initial[i]) return field.defaultValue;
    return field.value + (field.dataset.ending || "");
}

async function present(job, committed = false) {
    timer = undefined;
    if (job.ticket !== ticket) return;
    const cached = matchPreset?.(job.values, !committed && !worker && !loading);
    if (cached?.partial) {
        // Leave time for "4" to become "42" before downloading a runtime.
        timer = setTimeout(() => present(job, true), 415);
        return;
    }
    if (cached) {
        try {
            const changes = await cached.changes;
            if (job.ticket !== ticket) return;
            // No message was sent. Keep the worker draft unchanged.
            install(changes);
            complete();
            return;
        } catch {
            // A damaged example can still use the regular renderer.
        }
    }
    if (job.ticket !== ticket) return;
    pending = job;
    flush();
}

function edit() {
    // Invalidate the old reply immediately, even before debounce or IME commit.
    ticket++;
    pending = null;
    clearTimeout(timer);
    timer = undefined;
    retry.hidden = true;
    complete();
    reset.hidden = !reading.size && fields.every((field, i) => content(field, i) === base[i]);
    if (reset.hidden) {
        install([]);
        complete();
    } else if (!composing.size) {
        panel.setAttribute("aria-busy", "true");
        waiting = setTimeout(() => {
            status.setAttribute("data-wait", "");
            status.textContent = reading.size ? "読み込み中…" : "計算中…";
        }, 550);
        if (reading.size) return;
        timer = setTimeout(() => present({ticket, values:fields.map(content)}), 85);
    }
}
function typing(field) {
    readError = "";
    reading.delete(field);
    imported.delete(field);
}
panel.addEventListener("compositionstart", e => {
    typing(e.target);
    composing.add(e.target);
    edit();
});
panel.addEventListener("compositionend", e => { composing.delete(e.target); edit(); });
panel.addEventListener("input", e => {
    typing(e.target);
    if (e.isComposing) composing.add(e.target);
    edit();
});
panel.addEventListener("keydown", e => {
    if (e.key !== "Enter" || e.target.localName !== "input" || e.isComposing || timer === undefined) return;
    clearTimeout(timer);
    present({ticket, values:fields.map(content)}, true);
});
reset.onclick = () => {
    readError = "";
    composing.clear();
    reading.clear();
    imported.clear();
    fields.forEach((field, i) => { field.value = initial[i]; });
    edit();
};
retry.onclick = edit;
panel.hidden = false;
if (!fields.every((f, i) => f.value === initial[i])) edit();
