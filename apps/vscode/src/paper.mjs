// Only the native typesetter can nominate source ranges. Webview messages
// start from a visible entry or panel. Check all later edits against those ranges.
export function frameMap(previous, result) {
    const view = JSON.parse(result.view);
    if (!result.patch) return view.map;
    const {start,end,items} = view.entries;
    return {file:previous.file, entries:previous.entries.slice(0,start).concat(items,previous.entries.slice(end))};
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

// Authorize the active file from the last native frame. Keep byte ranges
// across bursts of typing before the next frame is available.
export function pageSession(map, inputs, index, token) {
    if (!Number.isSafeInteger(index)) return;
    const entry = map.entries[index];
    if (!entry || !["literal","embedding","spelling"].includes(entry.kind)) return;
    const file = entry.file || map.file;
    if (!file.endsWith(".yu") || !inputs.has(file)) return;
    return {file, token, value:inputs.get(file), ranges:pageRanges(map,file)};
}

export function pageRanges(map,file) {
    const ranges = map.entries.filter(e => (e.file || map.file) === file &&
        ["literal","embedding","spelling"].includes(e.kind))
        .map(({source:{start,end}}) => ({start,end})).sort((a,b) => a.start-b.start);
    const out = [];
    for (const range of ranges) {
        const last = out.at(-1);
        if (last && range.start <= last.end) last.end = Math.max(last.end,range.end);
        else out.push(range);
    }
    return out;
}

export function replaceOnPage(session, {start,end,text}) {
    if (![start,end].every(Number.isSafeInteger) || start < 0 || end < start ||
        typeof text !== "string" || text.includes("\r") || Buffer.byteLength(text) > 1024*1024) return;
    const bytes = Buffer.from(session.value);
    if (end > bytes.length || [start,end].some(i => (bytes[i] & 0xc0) === 0x80)) return;
    const range = session.ranges.find(r => r.start <= start && start <= r.end);
    if (!range) return;
    let covered = range.end;
    for (const r of session.ranges) {
        if (covered >= end) break;
        if (r.start > covered && /\S/u.test(bytes.subarray(covered,Math.min(end,r.start)).toString())) return;
        covered = Math.max(covered,r.end);
    }
    if (covered < end) return;
    const shift = Buffer.byteLength(text) - (end-start);
    const value = bytes.subarray(0,start).toString()+text+bytes.subarray(end).toString();
    const ranges = session.ranges.flatMap(r => r.end < start ? [r] :
        r.start > end ? [{start:r.start+shift,end:r.end+shift}] :
        r === range ? [{start:r.start,end:covered+shift}] : []);
    return {...session,ranges,value};
}
