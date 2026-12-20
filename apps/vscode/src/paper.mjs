// Only the native typesetter can nominate source ranges. Webview messages
// select a visible entry or panel by index, never by filename or byte offset.
export function frameMap(previous, result) {
    const view = JSON.parse(result.view);
    if (!result.patch) return view.map;
    const {start,end,items} = view.entries;
    return {file:previous.file, entries:previous.entries.slice(0,start).concat(items,previous.entries.slice(end))};
}

// Join contiguous literal clusters on a single baseline. A macro, a gap
// in the source or a new row ends the editable run.
export function literal(map, inputs, index, right) {
    if (!Number.isSafeInteger(index)) return;
    const hit = map.entries[index];
    if (hit?.kind !== "literal") return;
    const file = hit.file || map.file;
    if (!file.endsWith(".yu") || !inputs.has(file)) return;
    const p = hit.placement;
    const row = map.entries.filter(e => e.kind === "literal" && (e.file || map.file) === file &&
        e.placement.page === p.page && e.placement.paragraph === p.paragraph && e.placement.row === p.row);
    let a = row.indexOf(hit), b = a;
    const adjacent = (l,r) => l.source.end === r.source.start && l.placement.left <= r.placement.left;
    while (a && adjacent(row[a-1], row[a])) --a;
    while (b+1 < row.length && adjacent(row[b], row[b+1])) ++b;
    const start = row[a].source.start, end = row[b].source.end;
    const bytes = Buffer.from(inputs.get(file));
    const text = bytes.subarray(start,end).toString();
    if (start >= end || Buffer.byteLength(text) !== end-start || text.includes("\n")) return;
    const caret = bytes.subarray(start, right ? hit.source.end : hit.source.start).toString().length;
    return {file,start,end,text,caret,box:{...p,left:row[a].placement.left,right:row[b].placement.right}};
}

export function panelEdits(info, source, index, x, y) {
    if (![index,x,y].every(Number.isSafeInteger) || x < 0 || y < 0) return;
    const panel = info.area?.panels?.[index];
    const s = panel?.source;
    if (!s?.x || !s.y || x+panel.width > info.width || y+panel.height > info.height) return;
    const bytes = Buffer.from(source);
    const changes = [];
    for (const [key,value] of [["x",x],["y",y]]) {
        const {start,end} = s[key];
        const old = bytes.subarray(start,end).toString();
        if (start < s.command.start || end > s.command.end || !/^[0-9]+$/.test(old) || Number(old) !== panel[key]) return;
        if (panel[key] !== value) changes.push({start,end,text:String(value)});
    }
    return changes;
}
