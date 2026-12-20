// The textarea remains the only editing surface with an undo stack. This
// layer projects its UTF-16 selection onto the proof's UTF-8 source map.
export function paperEditor({source, desk, button, layer, current, active, go, update, motion, leave}) {
    let enabled = false, spelling, composing, follow = false;
    const encoder = new TextEncoder(), decoder = new TextDecoder();
    const offset = index => encoder.encode(source.value.slice(0, index)).length;
    const owns = (map, entry) => (entry.file || map.file) === active();
    const caret = () => source.selectionDirection === "backward" ? source.selectionStart : source.selectionEnd;

    // Several origins can surround one glyph. Enter the innermost
    // visible command, including one nested in a proof or caption.
    function command(frame, entry) {
        const bytes = encoder.encode(source.value);
        const {start, end} = entry.source;
        if (end > bytes.length) return;
        const text = decoder.decode(bytes.subarray(start, end));
        if (!/^(?:\\|\$|\[|#)/.test(text)) return;
        const display = text.startsWith("$$");
        const block = display || text.startsWith("#") || !frame.map.entries.some(e =>
            e.placement.paragraph === entry.placement.paragraph && owns(frame.map, e) &&
            (e.source.end <= start || e.source.start >= end));
        const first = decoder.decode(bytes.subarray(0, start)).length;
        const last = first + text.length;
        return {file: active(), start: first, end: last, originalEnd: last, block, display};
    }

    function atCursor(frame) {
        if (spelling && source.selectionStart >= spelling.start && source.selectionEnd <= spelling.end) return spelling;
        if (source.selectionStart !== source.selectionEnd) return;
        const at = offset(caret());
        const {map} = frame;
        const visible = frame.slides?.length && desk.querySelector("canvas:not([hidden])");
        let nearest;
        for (const e of map.entries) {
            if (e.kind !== "embedding" || !owns(map, e) ||
                (frame.slides?.length && (!visible || e.placement.page !== +visible.dataset.page))) continue;
            if (e.source.start < at && at < e.source.end &&
                (!nearest || e.source.end - e.source.start < nearest.source.end - nearest.source.start)) nearest = e;
        }
        if (!nearest) return;
        const next = command(frame, nearest);
        if (!next) return;
        // The body of a proof stays directly editable. A title or a
        // heading is one line command, including its literal text.
        const raw = source.value.slice(next.start, next.end);
        if (!raw.startsWith("#") && raw.includes("{") &&
            map.entries.some(e => e.kind === "literal" && owns(map, e) &&
                e.source.start <= at && at <= e.source.end && nearest.source.start < e.source.start &&
                e.source.end < nearest.source.end)) return;
        return next;
    }

    // A row can contain a tall equation or several font sizes. Use the
    // text run beside the insertion point, not the height of the row.
    let compositionStyle, insertion;
    function matchStyle(frame, p, sy) {
        let nearest, best = Infinity;
        for (const item of frame.pages[p.page - frame.first]) {
            const [key, x, baseline] = item;
            // 0 and 1 are the Japanese pair, 2 is math, 3–7 are Latin Modern text.
            const face = key >>> 16;
            if (face === 2 || face > 7 || baseline < p.top || baseline > p.bottom) continue;
            const distance = Math.abs(x - p.left);
            if (distance >= best) continue;
            best = distance;
            nearest = item;
            if (best < .001) break;
        }
        if (!nearest) return;
        const [key, , baseline, size, ink] = nearest;
        const face = key >>> 16;
        const font = face < 2 ? (face === 1 ? "YuBody" : "YuMincho") : "YuRoman" + face + ", YuMincho";
        return {font,
            size: size * sy, baseline: (baseline - p.top) * sy,
            ink: "#" + ink.toString(16).padStart(6, "0")};
    }

    function paint() {
        if (!enabled) return;
        const frame = current();
        if (!frame) return;
        const {map} = frame;
        const a = offset(source.selectionStart), b = offset(source.selectionEnd);
        const point = source.selectionDirection === "backward" ? a : b;
        const range = composing?.text && [offset(composing.start), offset(composing.start + composing.text.length)];
        const fragment = document.createDocumentFragment();
        const area = desk.getBoundingClientRect();
        const canvases = new Map();
        for (const canvas of desk.querySelectorAll("canvas:not([hidden])")) {
            const rect = canvas.getBoundingClientRect();
            canvases.set(+canvas.dataset.page, {x: rect.left - area.left + desk.scrollLeft,
                y: rect.top - area.top + desk.scrollTop, sx: rect.width / frame.width, sy: rect.height / frame.height});
        }
        const bands = [];
        let cursor, rightEdge, pinned;
        const file = active();
        for (const e of map.entries) {
            if (!canvases.has(e.placement.page) || !owns(map, e)) continue;
            const {start, end} = e.source, p = e.placement;
            if (start === point && motion.matches(file, point, p, p.left)) pinned = p;
            if (end === point && motion.matches(file, point, p, p.right)) pinned = {...p, left:p.right};
            if (start === point || (start < point && point < end && e.kind !== "embedding")) cursor ??= p;
            if (end === point) rightEdge = p;
            if (e.kind === "embedding") continue;
            const selected = range ? range[0] < end && start < range[1] : a < b && a < end && start < b;
            if (!selected && e.kind !== "spelling") continue;
            const last = bands.at(-1);
            if (last && last.page === p.page && last.row === p.row && last.paragraph === p.paragraph &&
                last.selected === selected && p.left <= last.right + .1) {
                last.right = Math.max(last.right, p.right);
                last.bottom = Math.max(last.bottom, p.bottom);
                last.top = Math.min(last.top, p.top);
            } else bands.push({...p, selected});
        }
        function mark(p, name, left = p.left) {
            const {x, y, sx, sy} = canvases.get(p.page);
            const node = document.createElement("span");
            node.className = name;
            node.style.left = x + left * sx + "px";
            node.style.top = y + p.top * sy + "px";
            node.style.height = Math.max(2, (p.bottom - p.top) * sy) + "px";
            if (p.selected !== undefined) node.style.width = (p.right - p.left) * sx + "px";
            fragment.append(node);
            return node;
        }
        for (const band of bands) {
            mark(band, !band.selected ? "paper-inline" : range ? "paper-composing" : "paper-range");
        }
        let focus;
        cursor = pinned ?? cursor;
        if (cursor) focus = mark(cursor, "paper-caret");
        else if (rightEdge) focus = mark(rightEdge, "paper-caret", rightEdge.right);
        const where = cursor ?? rightEdge;
        insertion = where && {page: where.page, style: () => matchStyle(frame, where, 1)};
        compositionStyle = where && (() => matchStyle(frame, where, canvases.get(where.page).sy));
        layer.replaceChildren(fragment);
        if (focus && follow) {
            const rect = focus.getBoundingClientRect();
            if (rect.top < area.top || rect.bottom > area.bottom) desk.scrollTop += rect.top - area.top - area.height / 3;
            if (rect.left < area.left || rect.right > area.right) desk.scrollLeft += rect.left - area.left - area.width / 3;
            follow = false;
        }
    }

    function locate() {
        if (!enabled || composing) return;
        follow = true;
        const frame = current();
        if (!frame) return;
        const next = atCursor(frame);
        if (next?.start !== spelling?.start || next?.end !== spelling?.end) {
            spelling = next;
            update();
        } else paint();
    }

    function reset() {
        motion.reset();
        const rebuild = Boolean(spelling);
        spelling = composing = compositionStyle = insertion = undefined;
        layer.replaceChildren();
        if (rebuild) update();
    }

    function toggle(on) {
        enabled = on;
        button.setAttribute("aria-pressed", String(on));
        source.focus({preventScroll: true});
        if (on) locate();
        else reset();
    }
    button.onclick = () => toggle(!enabled);
    source.addEventListener("selectionchange", locate);
    source.addEventListener("pointerdown", motion.reset);
    source.addEventListener("keydown", e => {
        if (!enabled || e.defaultPrevented || e.isComposing || composing) return;
        if (e.key === "Escape") {
            e.preventDefault();
            if (leave) leave(spelling);
            else toggle(false);
            return;
        }
        // A first deletion against a closed command exposes its spelling.
        // The next key goes through the native undo and composition stack.
        if (!spelling && !e.altKey && !e.ctrlKey && !e.metaKey &&
            (e.key === "Backspace" || e.key === "Delete") && source.selectionStart === source.selectionEnd) {
            const frame = current(), back = e.key === "Backspace", at = offset(caret());
            const edge = back ? "end" : "start";
            const hit = frame?.map.entries.find(item => item.kind === "embedding" &&
                owns(frame.map, item) && item.source[edge] === at);
            const next = hit && command(frame, hit);
            if (next) {
                e.preventDefault();
                motion.reset();
                spelling = next;
                update();
                return;
            }
        }
        if (!e.key.startsWith("Arrow") || e.altKey || e.ctrlKey || e.metaKey) {
            motion.reset();
            return;
        }
        const frame = current();
        if (!frame) return;
        const file = active(), point = offset(caret());
        const visible = frame.slides?.length ? desk.querySelector("canvas:not([hidden])") : null;
        const next = motion.move(frame, visible ? +visible.dataset.page : undefined, file, point, e.key);
        if (next === undefined) return; // e.g. the preamble in the source editor
        e.preventDefault();
        if (!next || (e.shiftKey && next.file !== file)) return;
        if (!e.shiftKey && source.selectionStart !== source.selectionEnd &&
            (e.key === "ArrowLeft" || e.key === "ArrowRight")) {
            const at = e.key === "ArrowLeft" ? source.selectionStart : source.selectionEnd;
            motion.reset();
            source.setSelectionRange(at, at);
        } else if (next.through && !e.shiftKey) {
            // Enter an editable command from the approached side. Opaque
            // commands are a single paper cell, even with a long spelling.
            go(next.file, next.through.source);
            const at = e.key === "ArrowRight" ? source.selectionStart + 1 : source.selectionEnd - 1;
            source.setSelectionRange(at, at);
            if (!atCursor(frame)) go(next.file, {start: next.byte, end: next.byte});
        } else {
            const anchor = e.shiftKey ? offset(source.selectionDirection === "backward" ?
                source.selectionEnd : source.selectionStart) : next.byte;
            go(next.file, {start: Math.min(anchor, next.byte), end: Math.max(anchor, next.byte)});
            if (anchor > next.byte) source.setSelectionRange(source.selectionStart, source.selectionEnd, "backward");
        }
        locate();
    });
    source.addEventListener("compositionstart", () => {
        if (!enabled || !compositionStyle || !current()) return;
        composing = {start: source.selectionStart, text: ""};
        const marker = layer.querySelector(".paper-caret");
        const style = compositionStyle?.();
        if (marker && style) {
            marker.style.fontFamily = style.font;
            marker.style.fontSize = style.size + "px";
            marker.style.color = style.ink;
            marker.style.setProperty("--baseline", style.baseline + "px");
        }
    });
    source.addEventListener("compositionupdate", e => {
        // Replacing a text node during composition splits Chromium's
        // native undo transaction. Let CSS display this attribute instead.
        if (!composing) return;
        composing.text = e.data;
        const marker = layer.querySelector(".paper-caret");
        // Until the first shaped frame arrives, give immediate feedback
        // in the surrounding typeface. Later frames already contain ink.
        if (marker?.style.fontFamily) marker.dataset.ime = e.data;
    });
    source.addEventListener("compositionend", () => { composing = false; });

    return {
        paint, reset, toggle,
        enabled: () => enabled,
        spelling: () => spelling,
        cursor: () => insertion,
        preediting: () => Boolean(composing),
        input(previous) {
            if (!enabled) return;
            motion.reset();
            follow = true;
            if (!spelling) return;
            const {start, end} = spelling;
            const value = source.value;
            const stop = end + value.length - previous.length;
            // Keep the interval editable even while its delimiters are
            // unbalanced, but never consume an edit in the surrounding text.
            const raw = value.slice(start, stop);
            if (stop <= start || (!spelling.block && raw.includes("\n")) ||
                !value.startsWith(previous.slice(0, start)) || !value.endsWith(previous.slice(end))) {
                spelling = undefined;
            } else spelling.end = stop;
        },
        click(frame, hit, x, extend) {
            if (!enabled) return false;
            const name = hit.file || frame.map.file;
            const {start, end} = hit.source;
            const p = hit.placement;
            // A cluster, including a ligature, has two pointer boundaries.
            const byte = x < (p.left + p.right) / 2 ? start : end;
            motion.reset();
            motion.remember(name, byte, p, byte === start ? p.left : p.right);
            const anchor = extend && name === active() ? offset(
                source.selectionDirection === "backward" ? source.selectionEnd : source.selectionStart) : undefined;
            if (hit.kind === "embedding") {
                go(name, hit.source);
                const at = source.selectionStart + 1;
                source.setSelectionRange(at, at);
                if (!atCursor(frame)) go(name, hit.source);
            } else if (anchor !== undefined) {
                go(name, {start: Math.min(anchor, byte), end: Math.max(anchor, byte)});
                if (anchor > byte) source.setSelectionRange(source.selectionStart, source.selectionEnd, "backward");
            } else {
                go(name, {start: byte, end: byte});
            }
            locate();
            return true;
        },
    };
}
