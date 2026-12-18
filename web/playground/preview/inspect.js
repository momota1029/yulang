// Manual queries never change the displayed proof. A selection change,
// a new tab or an edit can invalidate a reply even within one revision.
export function inspection(source, list, request, go, textRect, t) {
    let serial = 0, active, selected = 0;
    function hide() {
        active = undefined;
        list.hidden = true;
        list.replaceChildren();
        list.setAttribute("aria-label", t("補完候補", "Suggestions"));
        source.removeAttribute("aria-activedescendant");
    }
    function current() {
        return active && source.selectionStart === active.at && source.selectionEnd === active.end;
    }
    function place(reveal = false) {
        if (list.hidden || !active) return;
        const name = textRect(active.start);
        if (!name) {
            list.style.left = list.style.top = "";
            return;
        }
        const box = source.getBoundingClientRect();
        // A tab can restore a caret outside its current viewport. Bring
        // it into view once when opening/resizing, never while scrolling.
        if (reveal && (name.top < box.top || name.bottom > box.bottom)) {
            source.scrollTop += name.top - box.top - box.height / 3;
            // The editor syncs the mirror on scroll and calls place again.
        }
        const x = name.left - box.left;
        const below = name.bottom - box.top + 6;
        const above = name.top - box.top - list.offsetHeight - 6;
        const y = below + list.offsetHeight <= box.height - 4 ? below : above;
        list.style.left = Math.max(4, Math.min(x, box.width - list.offsetWidth - 4)) + "px";
        list.style.top = Math.max(4, Math.min(y, box.height - list.offsetHeight - 4)) + "px";
    }
    new ResizeObserver(() => place(true)).observe(source);
    function choose(index) {
        const items = active.items;
        if (!items.length) return;
        items[selected]?.setAttribute("aria-selected", "false");
        selected = (index + items.length) % items.length;
        items[selected].setAttribute("aria-selected", "true");
        source.setAttribute("aria-activedescendant", items[selected].id);
        items[selected].scrollIntoView({block:"nearest"});
    }
    function accept(name, target) {
        if (!current()) return hide();
        const {start, end, keyEnd} = active;
        hide();
        if (target) return go(name, target);
        const suffix = source.value.slice(end).match(/^[\p{L}\p{M}\p{N}_]*/u)[0];
        const stop = keyEnd ?? (source.selectionStart === end ? end + suffix.length : end);
        source.setRangeText(name, start, stop, "end");
        source.focus({preventScroll:true});
        source.dispatchEvent(new Event("input", {bubbles:true}));
    }
    function receive(id, answer) {
        if (id !== active?.id || !current()) return;
        if (!active.complete && !active.attachments) {
            hide();
            if (answer) go(...answer);
            return;
        }
        const note = answer?.note;
        if (active.attachments) {
            list.setAttribute("aria-label", active.complete ? t("添付資料の文献キー", "Attached citations") : t("添付資料の同名キー", "Matching keys in attachments"));
            answer = answer?.hits;
        } else if (Array.isArray(answer?.keys)) {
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
            const [name, summary, target] = Array.isArray(item) ? item : [item];
            if (!name.startsWith(active.prefix)) continue;
            const row = document.createElement("button");
            row.id = "name-" + list.childElementCount;
            row.tabIndex = -1;
            row.setAttribute("role","option");
            row.setAttribute("aria-selected", "false");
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
            row.onclick = () => accept(name, target);
            active.items.push(row);
            list.append(row);
        }
        if (note) {
            const message = document.createElement("div");
            message.setAttribute("role","status");
            message.textContent = note;
            list.append(message);
        }
        if (!list.childElementCount) return hide();
        list.hidden = false;
        place(true);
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
            // The library rejects empty keys before emitting a catalogue.
            // Offer explicitly labelled attachment keys in that empty slot.
            const empty = complete && at === end && left.endsWith('\\bib("') && source.value.startsWith('")', at);
            const attachments = empty || (!complete && e.shiftKey);
            const selection = attachments && source.value.slice(at, end);
            if (request({offset, cursor, complete, id, attachments, selection})) {
                e.preventDefault();
                active = {id, complete, start, at, end, prefix, attachments, items:[]};
            }
        } else if (!list.hidden && ["ArrowDown","ArrowUp","Tab","Enter"].includes(e.key)) {
            if (!active.items.length) {
                if (e.key === "Enter") e.preventDefault();
                return hide();
            }
            e.preventDefault();
            if (e.key === "Tab" || e.key === "Enter") active.items[selected].click();
            else choose(selected + (e.key === "ArrowDown" ? 1 : -1));
        } else if (active) {
            if (e.key === "Escape") e.preventDefault();
            hide();
        }
    });
    return {receive, hide, place};
}
