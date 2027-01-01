// Immediate fallback while the worker analyzes the current revision.
// Indices here are UTF-16 offsets.
const keywords = new Set(
    ("my our pub act struct enum type case if else for in use catch sub do " +
        "role impl with mod return guard last next rule error and or not true false")
        .split(" "),
);
const types = new Set("str bool float rat frac int any never list opt".split(" "));
const token = /\/\/[^\n]*|"(?:[^"\\]|\\[\s\S])*"?|'?[\p{L}_][\p{L}\p{M}\p{N}_]*|\d+(?:\.\d+)?|->|::|[+*/=<>!&|$:\\-]/gu;

function color(text: string, prev: string, next: string) {
    if (text.startsWith("//")) return "comment";
    if (text.startsWith('"')) return "string";
    if (text.startsWith("'")) return "typeParameter";
    const call = next === "(" || next === ":";
    if (prev === "." && /^[\p{L}_]/u.test(text)) return call ? "method" : "property";
    if (keywords.has(text)) return "keyword";
    if (types.has(text)) return "type";
    if (/^\d/.test(text)) return "number";
    if (text === ":") return "colon";
    if (/^[\p{L}_]/u.test(text)) return call ? "function" : undefined;
    return "operator";
}

export function highlight(target: HTMLElement, source: string): void {
    const fragment = document.createDocumentFragment();
    let cursor = 0;
    for (const match of source.matchAll(token)) {
        const start = match.index!;
        const kind = color(match[0], source[start - 1], source[start + match[0].length]);
        if (!kind) continue;
        fragment.append(source.slice(cursor, start));
        const span = document.createElement("span");
        span.className = "tok tok-" + kind;
        span.textContent = match[0];
        fragment.append(span);
        cursor = start + match[0].length;
    }
    fragment.append(source.slice(cursor), source.endsWith("\n") ? " " : "");
    target.replaceChildren(fragment);
}
