// A source offset at a soft wrap has two physical positions. Retain the
// chosen edge, and the desired x across short lines, until a different edit.
export function paperMotion() {
    let last, aim, cachedMap, cachedPage, rows;
    function reset() {
        last = aim = cachedMap = rows = undefined;
    }
    function remember(file, byte, p, x) {
        last = {file, byte, page: p.page, row: p.row, paragraph: p.paragraph, x};
    }
    function matches(file, byte, p, x) {
        return last && last.file === file && last.byte === byte && last.page === p.page &&
            last.row === p.row && last.paragraph === p.paragraph && Math.abs(last.x - x) < .01;
    }
    // Placements are in reading order, including columns and chapter
    // boundaries. Cache just the current viewport, never hidden overlays.
    function lines(map, page) {
        if (map === cachedMap && page === cachedPage) return rows;
        cachedMap = map;
        cachedPage = page;
        rows = [];
        for (const entry of map.entries) {
            const p = entry.placement;
            if (page !== undefined && p.page !== page) continue;
            let row = rows.at(-1);
            if (!row || row.page !== p.page || row.row !== p.row || row.paragraph !== p.paragraph) {
                row = {page:p.page, row:p.row, paragraph:p.paragraph, cells:[]};
                rows.push(row);
            }
            const file = entry.file || map.file;
            const {start, end} = entry.source;
            const prev = row.cells.at(-1);
            if (prev && prev.file === file && prev.start === start && prev.end === end) {
                // A command can produce many glyphs at a single call site.
                prev.right = p.right;
            } else {
                row.cells.push({file, start, end, left:p.left, right:p.right, entry});
            }
        }
        return rows;
    }
    function move(map, page, file, point, key) {
        const all = lines(map, page);
        let hit, edge;
        find: for (let r = 0; r < all.length; r++) {
            const cells = all[r].cells;
            for (let i = 0; i < cells.length; i++) {
                const c = cells[i];
                if (c.file !== file || point < c.start || point > c.end) continue;
                const right = point === c.end, x = right ? c.right : c.left;
                const here = {r, i, right, x};
                if (matches(file, point, all[r], x)) {
                    hit = here;
                    break find;
                }
                if (right) edge = here;
                else hit ??= here;
            }
        }
        hit ??= edge;
        if (!hit) return;
        const forward = key === "ArrowRight" || key === "ArrowDown";
        const vertical = key === "ArrowDown" || key === "ArrowUp";
        const delta = forward ? 1 : -1;
        let {r, i, right} = hit;
        if (vertical) {
            aim ??= hit.x;
            r += delta;
            if (!all[r]) return null;
            let distance = Infinity;
            for (const [j, c] of all[r].cells.entries()) {
                for (const side of [false, true]) {
                    const d = Math.abs((side ? c.right : c.left) - aim);
                    if (d >= distance) continue;
                    distance = d;
                    i = j;
                    right = side;
                }
            }
        } else {
            aim = undefined;
            if (right === forward) i += delta;
            right = forward;
            if (!all[r].cells[i]) {
                r += delta;
                if (!all[r]) return null;
                i = forward ? 0 : all[r].cells.length - 1;
                // A paragraph break or discarded whitespace separates
                // distinct insertion points. A soft wrap shares one.
                const c = all[r].cells[i];
                if (c.file !== file || (forward ? c.start : c.end) !== point) right = !forward;
            }
        }
        const c = all[r].cells[i];
        const byte = right ? c.end : c.start;
        remember(c.file, byte, all[r], right ? c.right : c.left);
        return {file:c.file, byte, through: !vertical && right === forward && c.entry.kind === "embedding"
            ? c.entry : undefined};
    }
    return {move, reset, remember, matches};
}
