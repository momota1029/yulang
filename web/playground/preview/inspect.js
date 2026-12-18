// Manual queries never change the displayed proof. A selection change,
// a new tab or an edit can invalidate a reply even within one revision.
export function inspection(source, list, request, go, textRect) {
    let serial = 0, active, selected = 0;
    function hide() {
        active = undefined;
        list.hidden = true;
        list.replaceChildren();
        source.removeAttribute("aria-activedescendant");
    }
    function current() {
        return active && source.selectionStart === active.at && source.selectionEnd === active.end;
    }
    function place() {
        if (list.hidden || !active) return;
        const name = textRect(active.start);
        if (!name) {
            list.style.left = list.style.top = "";
            return;
        }
        const box = source.getBoundingClientRect();
        const x = name.left - box.left;
        const below = name.bottom - box.top + 6;
        const above = name.top - box.top - list.offsetHeight - 6;
        const y = below + list.offsetHeight <= box.height - 4 ? below : above;
        list.style.left = Math.max(4, Math.min(x, box.width - list.offsetWidth - 4)) + "px";
        list.style.top = Math.max(4, Math.min(y, box.height - list.offsetHeight - 4)) + "px";
    }
    new ResizeObserver(place).observe(source);
    function choose(index) {
        const items = list.children;
        selected = (index + items.length) % items.length;
        for (const [i, row] of Array.from(items).entries()) {
            row.setAttribute("aria-selected", String(i === selected));
        }
        source.setAttribute("aria-activedescendant", items[selected].id);
        items[selected].scrollIntoView({block:"nearest"});
    }
    function accept(name) {
        if (!current()) return hide();
        const {start, end, keyEnd} = active;
        hide();
        const suffix = source.value.slice(end).match(/^[\p{L}\p{M}\p{N}_]*/u)[0];
        const stop = keyEnd ?? (source.selectionStart === end ? end + suffix.length : end);
        source.setRangeText(name, start, stop, "end");
        source.focus({preventScroll:true});
        source.dispatchEvent(new Event("input", {bubbles:true}));
    }
    function receive(id, answer) {
        if (id !== active?.id || !current()) return;
        if (!active.complete) {
            hide();
            if (answer) go(...answer);
            return;
        }
        if (Array.isArray(answer?.keys)) {
            // These candidates already match the entire prefix up to the
            // cursor. Replace the complete key, including punctuation.
            const start = active.at - answer.before;
            const end = active.at + answer.after;
            if (active.end > end || start < 0 || end > source.value.length) return hide();
            active.start = start;
            active.keyEnd = end;
            active.prefix = "";
            answer = answer.keys;
        }
        for (const item of answer ?? []) {
            const [name, summary] = Array.isArray(item) ? item : [item];
            if (!name.startsWith(active.prefix)) continue;
            const row = document.createElement("button");
            row.id = "name-" + list.childElementCount;
            row.tabIndex = -1;
            row.setAttribute("role","option");
            row.value = name;
            if (summary) {
                const key = document.createElement("span");
                key.textContent = name;
                const detail = document.createElement("small");
                detail.textContent = summary;
                row.className = "citation";
                row.title = name + "　" + summary;
                row.append(key, detail);
            } else {
                row.textContent = name;
            }
            row.onmousedown = e => e.preventDefault();
            row.onclick = () => accept(name);
            list.append(row);
        }
        if (!list.childElementCount) return hide();
        list.hidden = false;
        place();
        choose(0);
    }
    source.addEventListener("pointerdown",hide);
    source.addEventListener("blur",hide);
    source.addEventListener("selectionchange",() => { if (active && !current()) hide(); });
    source.addEventListener("keydown", e => {
        if (e.isComposing) return;
        const complete = (e.ctrlKey || e.metaKey) && e.code === "Space";
        if (e.key === "F12" || complete) {
            hide();
            const at = source.selectionStart, end = source.selectionEnd;
            const left = source.value.slice(0,at);
            const prefix = complete ? left.match(/[\p{L}\p{M}\p{N}_]*$/u)[0] : "";
            const start = at - prefix.length;
            const encoder = new TextEncoder();
            const offset = encoder.encode(left.slice(0,start)).length;
            const cursor = prefix ? offset + encoder.encode(prefix).length : offset;
            const id = ++serial;
            if (request({offset, cursor, complete, id})) {
                e.preventDefault();
                active = {id, complete, start, at, end, prefix};
            }
        } else if (!list.hidden && ["ArrowDown","ArrowUp","Tab","Enter"].includes(e.key)) {
            e.preventDefault();
            if (e.key === "Tab" || e.key === "Enter") accept(list.children[selected].value);
            else choose(selected + (e.key === "ArrowDown" ? 1 : -1));
        } else if (active) {
            if (e.key === "Escape") e.preventDefault();
            hide();
        }
    });
    return {receive, hide, place};
}
