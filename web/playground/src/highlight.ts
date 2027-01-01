type Span = {start:number; end:number};
export type Color = [number,number,string];

// Keep the worker's full identifier range for selection and definition jumps.
export function colors(tokens:{range:Span; kind:string; sigil?:boolean}[]) {
    const spans:Color[] = [];
    for (const {range:{start,end}, kind, sigil} of tokens) {
        if (sigil) spans.push([start,start+1,"sigil"]);
        spans.push([sigil ? start+1 : start,end,kind]);
    }
    return spans;
}

// Both lists follow source order. Paint the intervening uncolored text
// too, since a stray delimiter can be the only error on a line.
export function highlight(source:string, spans:Color[], problems:{range:Span}[] = []) {
    const fragment = document.createDocumentFragment();
    let cursor = 0, next = 0, issueEnd = 0;
    function span(end:number, classes:string) {
        const item = document.createElement("span");
        item.className = classes;
        item.dataset.start = String(cursor);
        item.textContent = source.slice(cursor,end);
        fragment.append(item);
    }
    function append(end:number, kind?:string) {
        while (cursor < end) {
            while (next < problems.length && problems[next].range.start <= cursor) {
                const r = problems[next++].range;
                if (r.end === cursor) span(cursor,"missing");
                issueEnd = Math.max(issueEnd,r.end);
            }
            const issue = cursor < issueEnd;
            const stop = Math.min(end, problems[next]?.range.start ?? end, issue ? issueEnd : end);
            if (kind || issue) {
                span(stop,"tok" + (kind ? " tok-"+kind : "") + (issue ? " issue" : ""));
            } else {
                fragment.append(source.slice(cursor,stop));
            }
            cursor = stop;
        }
    }
    for (const [start, end, kind] of spans) {
        append(start);
        append(end,kind);
    }
    append(source.length);
    if (next < problems.length) span(cursor,"missing");
    if (source.endsWith("\n")) fragment.append(" ");
    return fragment;
}
