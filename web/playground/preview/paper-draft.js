// Transient projection of a local edit. Never use these estimated advances
// as the base for a worker patch, an export, or a source replacement.
const encoder = new TextEncoder();
const bytes = text => encoder.encode(text).length;
const clusters = Intl.Segmenter && new Intl.Segmenter(undefined, {granularity: "grapheme"});
let ruler;

function delta(old, value, caret) {
    let a = 0, b = old.length, c = value.length;
    while (a < caret && a < b && old[a] === value[a]) a++;
    while (a < b && a < c && old[b - 1] === value[c - 1]) { b--; c--; }
    if (a === b && a === c) return;
    if (a && /[\uD800-\uDBFF]/.test(old[a - 1])) a--;
    if (b < old.length && /[\uDC00-\uDFFF]/.test(old[b])) { b++; c++; }
    const insert = value.slice(a, c);
    if (insert.length > 1024 || /[\n\r\t]/.test(insert + old.slice(a, b))) return;
    const start = bytes(old.slice(0, a)), removed = bytes(old.slice(a, b));
    return {start, end: start + removed, insert, shift: bytes(insert) - removed};
}

function translated(item, dx, dy) {
    if (!dx && !dy) return item;
    const moved = item.slice();
    moved[1] += dx;
    moved[2] += dy;
    if (item[0] === -1) { moved[3] += dx; moved[4] += dy; }
    return moved;
}

function shifted(range, change) {
    if (range.start < change.end) return range;
    return {start:range.start + change.shift, end:range.end + change.shift};
}

// Split at shaped cluster edges. A generated call can have several ink
// items, but its source span is never divided into editable characters.
export function project(frame, file, old, value, caret) {
    const {area, map, pages} = frame;
    if (!clusters || !area || area.columns_at != null || frame.slides?.length) return;
    const change = delta(old, value, caret);
    if (!change) return;
    const {start, end, insert} = change;
    const owns = e => (e.file || map.file) === file;
    const editable = e => e.kind !== "embedding" && owns(e);
    let anchor;
    for (const e of map.entries) {
        if (!editable(e)) continue;
        if (e.source.start === start) { anchor = e; break; }
        if (e.source.end === start) anchor = e;
    }
    if (!anchor) return;
    const p = anchor.placement, page = p.page, sheet = page - frame.first;
    const rows = [], cells = [];
    let first, stop;
    for (const [i, e] of map.entries.entries()) {
        const q = e.placement;
        if (q.paragraph !== p.paragraph) {
            if (owns(e) && e.source.start < end && start < e.source.end) return;
            continue;
        }
        if (q.page !== page || !owns(e) || (stop !== undefined && stop !== i)) return;
        first ??= i;
        stop = i + 1;
        if (q.row !== rows.at(-1)?.row) rows.push({row:q.row, top:q.top, bottom:q.bottom, cells:[]});
        const line = rows.at(-1);
        line.top = Math.min(line.top, q.top);
        line.bottom = Math.max(line.bottom, q.bottom);
        const cell = {entry:e, width:q.right - q.left, ink:[]};
        line.cells.push(cell);
        cells.push(cell);
    }
    if (first === undefined || cells.length > 4096 || rows.length > 80) return;
    const at = cells.findIndex(c => c.entry === anchor);
    const from = at + (anchor.source.end === start ? 1 : 0);
    let to = from, cursor = start;
    while (cursor < end) {
        const entry = cells[to++]?.entry;
        if (!entry || !editable(entry) || entry.source.start !== cursor || entry.source.end <= cursor) return;
        cursor = entry.source.end;
    }
    if (cursor !== end) return;
    const top = rows[0].top, bottom = rows.at(-1).bottom;
    const rest = [];
    // Bind existing shapes to their old clusters in drawing order. Leave
    // the rest of the page intact, including the page number and header.
    for (const item of pages[sheet]) {
        const [, x, y] = item;
        if (y < top || y > bottom) { rest.push(item); continue; }
        const row = rows.find(l => y >= l.top && y <= l.bottom);
        if (!row) return;
        let lo = 0, hi = row.cells.length;
        while (lo + 1 < hi) {
            const mid = (lo + hi) >> 1;
            if (row.cells[mid].entry.placement.left <= x + .02) lo = mid;
            else hi = mid;
        }
        row.cells[lo].ink.push(item);
    }
    const base = cells[at].ink.find(([k]) => k === -4 || (k >= 0 && (k >>> 16) <= 1));
    if (!base) return;
    const [key, , baseline, size] = base;
    const font = key === -4 ? base[4] : (key >>> 16) === 1 ? "YuBody" : "YuMincho";
    const fresh = [];
    if (insert) {
        ruler ??= document.createElement("canvas").getContext("2d");
        ruler.font = "100px " + font;
        let byte = start;
        for (const {segment} of clusters.segment(insert)) {
            const width = ruler.measureText(segment).width * size / 100;
            const source = {start:byte, end:byte + bytes(segment)};
            const entry = {...anchor, source, placement:{...p, right:p.left + width}};
            fresh.push({entry, width, ink:[[-4, p.left, baseline, size, font, segment, base.at(-1)]]});
            byte = source.end;
        }
    }
    cells.splice(from, to - from, ...fresh);
    if (!cells.length) return;
    const left = area.left[page % 2], right = left + area.width;
    const leading = area.leading;
    const entries = [], ink = [];
    let line = 0, x = cells[0].entry.placement.left;
    if (from === 0) x = rows[0].cells[0].entry.placement.left;
    if (x < left - .5 || x >= right || leading <= 0) return;
    for (const [i, cell] of cells.entries()) {
        const {entry, width} = cell, q = entry.placement;
        if (x + width > right + .05 && x > left + .05 && i) {
            line++;
            x = left;
        }
        const dy = top + line * leading - q.top;
        const placement = {...q, row:rows[0].row + line, top:q.top + dy, bottom:q.bottom + dy, left:x, right:x + width};
        const source = i < from + fresh.length ? entry.source : shifted(entry.source, change);
        entries.push({...entry, source, placement});
        for (const item of cell.ink) ink.push(translated(item, x - q.left, dy));
        x += width;
    }
    const extra = line + 1 - rows.length, drop = extra * leading;
    const after = map.entries.slice(stop).map(e => {
        const q = e.placement;
        const source = owns(e) ? shifted(e.source, change) : e.source;
        if (!drop || q.page !== page || q.top < bottom || q.top > area.bottom) {
            return source === e.source ? e : {...e, source};
        }
        return {...e, source, placement: {...q, top:q.top + drop, bottom:q.bottom + drop, row:q.row + extra}};
    });
    const output = pages.slice();
    output[sheet] = rest.map(item => item[2] > bottom && item[2] <= area.bottom ?
        translated(item, 0, drop) : item).concat(ink);
    return {...frame, pages:output, map:{file:map.file, entries:map.entries.slice(0,first).concat(entries,after)}};
}
