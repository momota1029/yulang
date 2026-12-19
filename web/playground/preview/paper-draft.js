// Only the adapters to the browser's fonts, source buffers and canvas live
// here. Each edit is projected from the accepted proof, including rapid input.
const encoder = new TextEncoder();
const bytes = (value, index) => encoder.encode(value.slice(0, index)).length;
let ruler;

export function paperSurface(Surface, files) {
    let accepted, draft;
    function surface(frame) {
        const slot = frame.projection ? draft : accepted;
        if (slot?.map === frame.map) return slot.view;
        slot?.view.free();
        const view = new Surface(JSON.stringify(frame.map), frame.width, frame.height);
        if (frame.projection) draft = {map: frame.map, view};
        else accepted = {map: frame.map, view};
        return view;
    }
    function project(frame, file, previous, value, head, spelling, cursor) {
        const prior = frame.projection;
        if (prior && prior.file !== file) return;
        const base = prior?.base ?? frame, old = prior?.old ?? previous;
        const {area, width, height, map} = base;
        const page = prior?.page ?? cursor?.page;
        const style = prior?.style ?? cursor?.style();
        if (page == null || !style || !area || !area.em) return;
        const slide = base.slides?.find(s => s.first <= page && page < s.end);
        const reveal = spelling && {start: bytes(value, spelling.start), end: bytes(value, spelling.end)};
        ruler ??= document.createElement("canvas").getContext("2d");
        ruler.font = "100px " + style.font;
        const neighbors = Object.create(null);
        for (const e of map.entries) {
            const name = e.file || map.file;
            if (e.placement.page === page && name !== file) neighbors[name] = files[name];
        }
        const edit = {area, file, neighbors, page, last: slide ? slide.end - 1 : page, head: bytes(value, head), reveal};
        const output = surface(base).project(old, value, JSON.stringify(edit), {
            advance: g => ruler.measureText(g).width * style.size / (100 * area.em),
        });
        if (!output) return;
        const {ops, sites, removed, inserted} = JSON.parse(output);
        const entries = [];
        const shift = inserted.end - removed.end;
        let replaced = false;
        for (const e of map.entries) {
            const own = (e.file || map.file) === file;
            if (e.placement.page === page) {
                if (replaced) continue;
                replaced = true;
                for (const s of sites) {
                    const placement = {page, row: s.row, paragraph: s.paragraph,
                        left: s.left * width, right: s.right * width,
                        top: s.top * height, bottom: s.bottom * height};
                    entries.push({file: s.file, kind: s.kind, source: s.range, placement});
                }
            } else if (!own || e.source.end <= removed.start) {
                entries.push(e);
            } else if (e.source.start >= removed.end) {
                const source = {start: e.source.start + shift, end: e.source.end + shift};
                entries.push({...e, source});
            }
        }
        if (!replaced) return;
        return {...base, map: {file: map.file, entries}, projection: {file, page, base, old, ops, style}};
    }
    return {surface, project};
}
