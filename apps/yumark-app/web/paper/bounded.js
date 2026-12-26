const bar = document.querySelector("[data-bounded]");
if (typeof DecompressionStream === "undefined") {
    bar.remove();
    return;
}
const fields = [...bar.querySelectorAll("input")];
const outputs = [...bar.querySelectorAll("output")];
const initial = fields.map(f => Number(f.defaultValue));
const base = [];
for (const cell of document.querySelectorAll("[data-paper-slot]")) {
    base[Number(cell.dataset.paperSlot)] = cell;
}
const active = base.slice();
let values = initial;
let loading, selections, timer, generation = 0;

async function decode(data) {
    const bytes = Uint8Array.fromBase64
        ? Uint8Array.fromBase64(data)
        : Uint8Array.from(atob(data), ch => ch.charCodeAt(0));
    const stream = new Response(bytes).body.pipeThrough(new DecompressionStream("gzip"));
    return new Response(stream).json();
}

async function unpack(data) {
    const slots = await decode(data);
    if (slots.length !== base.length) throw Error("Missing typeset fragment");
    return slots;
}

function clamp(requested) {
    const next = [];
    fields.forEach((field, i) => {
        if (field.hasAttribute("data-parent")) field.max = next[field.dataset.parent];
        field.valueAsNumber = Math.min(+field.max, Math.max(+field.min, requested[i]));
        next.push(field.valueAsNumber);
    });
    return next;
}

// The publisher permits at most 32 axes. Keep one bit per input actually
// read on this path, including the inputs deciding which branch to follow.
function lookup(choice, input) {
    let reads = 0;
    while (Array.isArray(choice)) {
        const [axis, low, branches] = choice;
        reads |= 1 << axis;
        choice = branches[input[axis] - low];
    }
    if (!Number.isInteger(choice)) throw Error("Missing input combination");
    return {index: choice, reads};
}

function fragment(html, i) {
    if (html === null) return base[i];
    const svg = base[i].localName === "g";
    const template = document.createElement("template");
    // Only the publisher's own validated, typeset markup enters this sink.
    template.innerHTML = svg ? "<svg>" + html + "</svg>" : html;
    const root = svg ? template.content.firstElementChild : template.content;
    const node = root.firstElementChild;
    if (root.childElementCount !== 1 || node.localName !== base[i].localName ||
        node.dataset.paperSlot !== String(i)) throw Error("Invalid typeset fragment");
    return node;
}

async function select(requested, save) {
    const ticket = ++generation;
    if (load.more) bar.removeAttribute("aria-busy");
    const address = location.hash;
    clearTimeout(timer);
    const next = clamp(requested);
    let changed = 0;
    next.forEach((n, i) => { if (n !== values[i]) changed |= 1 << i; });
    if (changed) {
        try {
            const slots = await (loading ??= load());
            if (ticket !== generation) return;
            if (!slots) {
                clamp(values);
                return;
            }
            const before = selections ?? slots.map(s => lookup(s.choice, values));
            const changes = [];
            const after = before.map((old, i) => {
                if (!(old.reads & changed)) return old;
                const {choice, variants} = slots[i];
                const result = lookup(choice, next);
                if (result.index !== old.index) changes.push([i, variants[result.index]]);
                // Equal output may still have a different set of reads.
                return result;
            });
            const pending = load.more?.(changes);
            if (pending) {
                bar.setAttribute("aria-busy", "true");
                const ready = await pending;
                if (ticket !== generation) return;
                bar.removeAttribute("aria-busy");
                if (!ready) {
                    clamp(values);
                    return;
                }
            }
            // Resolve and validate every changed part before touching the page.
            for (const change of changes) change[1] = fragment(change[1], change[0]);
            for (const [i, node] of changes) {
                active[i].replaceWith(node);
                active[i] = node;
            }
            selections = after;
            values = next;
        } catch {
            if (ticket === generation) {
                removeEventListener("hashchange", restore);
                for (const link of document.querySelectorAll("a[data-setting]")) {
                    link.replaceWith(...link.childNodes);
                }
                bar.hidden = true;
                bar.remove();
            }
            return;
        }
    }
    outputs.forEach((output, i) => { output.value = values[i]; });
    if (save) timer = setTimeout(() => {
        // The reader may have followed a footnote during unpack or debounce.
        if (location.hash !== address) return;
        const hash = fields.map((f, i) => f.name + "=" + values[i]).join("&");
        try { history.replaceState(history.state, "", "#" + hash); } catch {}
    }, 120);
}

function restore() {
    if (!location.hash) return select(initial, false);
    const query = new URLSearchParams(location.hash.slice(1));
    if ([...query].length !== fields.length) return;
    const raw = fields.map(f => query.get(f.name));
    if (raw.every(s => /^-?\d+$/.test(s) && Number.isSafeInteger(+s))) {
        select(raw.map(Number), false);
        bar.scrollIntoView({block: "nearest"});
    }
}

// An ordinary coordinate pair is still plain math. Only examples named by
// the author and checked against all declarations become links.
for (const cell of document.querySelectorAll("[data-paper-example]")) {
    const link = document.createElement("a");
    const query = new URLSearchParams(cell.dataset.paperExample);
    link.dataset.setting = "";
    link.href = "#" + query;
    link.draggable = false;
    link.setAttribute("aria-label", fields.map(f => f.labels[0].textContent + " " + query.get(f.name)).join("、"));
    link.addEventListener("click", () => {
        clearTimeout(timer);
        if (location.hash === link.hash) restore();
    });
    cell.replaceWith(link);
    link.append(cell);
}

bar.addEventListener("input", () => select(fields.map(f => f.valueAsNumber), true));
addEventListener("hashchange", restore);
clamp(initial);
bar.hidden = false;
restore();
