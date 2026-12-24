// Only consume the closed HTML format written by math_pdf --html.
// A formula is one indivisible SVG + accessible MathML pair.
import {readFileSync} from "node:fs";
import {gzipSync} from "node:zlib";
import {escape} from "../render.mjs";

const asset = name => readFileSync(new URL(name, import.meta.url), "utf8");
const formula = /<span data-formula=''[^>]*><svg\b.*?<\/svg><math display='(?:inline|block)'>.*?<\/math><\/span>/;
const drawing = /<svg data-source='[^']+'[^>]*>.*?<\/svg>/;
const text = /<span data-source='[^']+'[^>]*>[^<]*<\/span>/;
const item = new RegExp([formula, drawing, text].map(re => re.source).join("|"), "gs");
// Formulas::insert deliberately emits empty alignment cells without SVG.
const empty = /<math display='(?:inline|block)'[^>]*>(?:<mrow><\/mrow>)?<\/math>/g;
const end = "</body></html>";

export function compose(documents, choices, initial = null) {
    const start = initial === null ? 0 : choices.indexOf(initial);
    if (documents.length !== (choices.length || 1) || start < 0) throw Error("Invalid choices.");
    const outlines = new Map();
    const frames = documents.map(html => {
        if (!html.includes("<body>\n") || !html.trimEnd().endsWith(end)) {
            throw Error("Expected math_pdf --html output.");
        }
        const cells = [...html.matchAll(item)].map(([cell]) =>
            cell.startsWith("<span data-formula=") ? share(cell, outlines) : cell);
        const gaps = html.split(item);
        if (gaps.some(s => s.includes("<span data-formula=") || s.replace(empty, "").includes("<math "))) {
            throw Error("An equation has no typeset SVG. Check the fonts and math_pdf diagnostics.");
        }
        return {cells, gaps};
    });
    const first = frames[start];
    const others = frames.filter(frame => frame !== first);
    // Keep the outer element, source location, references, style and
    // figure dimensions stable. Only the content inside it may change.
    const tag = cell => cell.slice(0, cell.indexOf(">"));
    for (const {gaps, cells} of others) {
        if (gaps.length !== first.gaps.length || gaps.some((gap, i) => gap !== first.gaps[i]) ||
                cells.some((cell, i) => tag(cell) !== tag(first.cells[i]))) {
            throw Error("Choices may change formulas, drawings and text only. Keep their enclosing layout fixed.");
        }
    }
    const indices = first.cells.flatMap((cell, i) =>
        others.some(frame => frame.cells[i] !== cell) ? [i] : []);
    if (others.length && !indices.length) throw Error("No content varies between choices.");
    let extra = "";
    if (indices.length) {
        const alternates = frames.map(({cells}, n) =>
            n === start ? null : indices.map(i => cells[i]).join(""));
        const [control, host] = initial === null
            ? buttons(choices, alternates) : slider(choices, alternates, start);
        const bar = '<nav data-choices aria-label="値を選択" hidden>' + control + "</nav>\n";
        placeControls(first, indices[0], bar);
        for (const i of indices) {
            first.cells[i] = first.cells[i].replace(" ", " data-choice-cell ");
        }
        extra = host;
        first.gaps[0] = first.gaps[0].replace("<body>\n",
            "<style>" + asset("choices.css") + "</style>\n<body>\n");
    }
    // Neither definitions nor alternate layouts participate in line breaking.
    const definitions = [...outlines].map(([d, id]) => "<path id='" + id + "' d='" + d + "'/>");
    const sheet = !definitions.length ? "" :
        "<svg aria-hidden='true' focusable='false' style='position:absolute;width:0;height:0;margin:0'><defs>"
        + definitions.join("") + "</defs></svg>\n";
    const body = first.cells.map((cell, i) => first.gaps[i] + cell).join("") + first.gaps.at(-1);
    return body.replace(end, () => sheet + extra + end);
}

function buttons(choices, pieces) {
    const control = choices.map((label, i) =>
        '<button type="button" aria-pressed="' + (i === 0) + '">' + escape(label) + "</button>"
    ).join("");
    const templates = pieces.slice(1).map(html => "<template>" + html + "</template>");
    return [control, templates.join("") + "<script>(() => {\n" + asset("choices.js") + "\n})();</script>\n"];
}

// Long ranges have many similar alternatives. Transfer only the fragments
// that change, and keep them outside the DOM until the reader selects one.
function slider(choices, pieces, start) {
    const label = escape(choices[start]);
    const control = '<input type="range" min="0" max="' + (choices.length - 1) + '" value="' + start
        + '" aria-label="値を選択" aria-valuetext="' + label + '"><output>' + label + "</output>";
    const data = gzipSync(JSON.stringify([choices, pieces]), {level: 9}).toString("base64");
    const host = '<script>(() => {\nconst data = "' + data + '";\n' + asset("slider.js") + "\n})();</script>\n";
    return [control, host];
}

// A changed right-hand side can follow many unchanged cells. Insert
// before their block, never between the two sides of an equation.
function placeControls({cells, gaps}, first, bar) {
    if (cells[first].startsWith("<svg ")) {
        gaps[first] += bar;
        return;
    }
    for (let i = first; i >= 0; --i) {
        const gap = gaps[i];
        const start = [...gap.matchAll(/<(?:div class='(?:equations|multline)|p |h[1-6] )/g)].at(-1)?.index;
        if (start !== undefined) {
            gaps[i] = gap.slice(0, start) + bar + gap.slice(start);
            return;
        }
    }
    gaps[0] = gaps[0].replace("<body>\n", () => "<body>\n" + bar);
}

// Formula-local ids change with the position of the formula. Share only
// identical geometry. Keep each use's transform, fill and baseline intact.
function share(cell, outlines) {
    const ids = new Map();
    const without = cell.replace(/<path id='(yu-\d+-\d+-\d+)' d='([^']+)'\/>/g, (_, local, d) => {
        if (!outlines.has(d)) outlines.set(d, "ym-g" + outlines.size);
        ids.set(local, outlines.get(d));
        return "";
    });
    return without.replaceAll("<defs></defs>", "").replace(/<use href='#([^']+)'/g, (_, local) => {
        if (!ids.has(local)) throw Error("Missing formula outline " + local);
        return "<use href='#" + ids.get(local) + "'";
    });
}
