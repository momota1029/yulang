// Run with Node 24+ after building the Playground Wasm module.
// The baseline is the original first frame. Read its emitted spans without a browser.
import {readFileSync, readdirSync} from "node:fs";
import {resolve} from "node:path";
import {pathToFileURL} from "node:url";
const root = resolve("web/playground");
const file = path => readFileSync(resolve(root,path),"utf8");
const wasm = resolve(root, "src/wasm");
const {initSync, Playground} = await import(pathToFileURL(resolve(wasm,"yu_playground.js")));
const {draft} = await import(pathToFileURL(resolve(root,"preview/colors.js")));
const {highlight} = await import(pathToFileURL(resolve(process.argv[2])));
initSync({module:readFileSync(resolve(wasm,"yu_playground_bg.wasm"))});
const pg = new Playground();

function baseline(source) {
    let pos = 0;
    const spans = [];
    globalThis.document = {
        createElement: () => ({}),
        createDocumentFragment: () => ({append(...items) {
            for (const item of items) {
                if (typeof item === "string") pos += item.length;
                else {
                    const end = pos + item.textContent.length;
                    spans.push([pos,end,item.className.slice(8)]);
                    pos = end;
                }
            }
        }}),
    };
    highlight({replaceChildren(){}},source);
    return spans;
}
function full(source) {
    const spans = [];
    const {files:[{tokens}]} = JSON.parse(pg.analyze(source));
    const bytes = Buffer.from(source);
    let cursor = 0, end = 0;
    for (const {range:r,kind,sigil} of tokens) {
        const word = bytes.subarray(r.start,r.end).toString();
        let a = end + bytes.subarray(cursor,r.start).toString().length;
        end = a + word.length;
        if (sigil) spans.push([a,++a,"sigil"]);
        spans.push([a,end,kind]);
        cursor = r.end;
    }
    return spans;
}
// Compare foreground colors, not token segmentation. Equal colors in both themes
// share a key. Spaces and newlines do not contribute visible ink.
const aliases = {variable:"plain", method:"function", enum:"type", enumMember:"type", regexp:"type",
    escape:"event", keyword:"operator", colon:"operator", label:"pattern"};
function paint(source, spans) {
    const out = Array(source.length).fill("plain");
    for (const [start,end,kind] of spans) out.fill(aliases[kind] ?? kind,start,end);
    return out;
}
const stats = {};
const counts = {};
function compare(label, source, actual, expected) {
    const a = paint(source,actual), b = paint(source,expected);
    const s = stats[label] ??= {files:0, characters:0, different:0};
    s.files++;
    for (let i = 0; i < source.length; i++) {
        if (/\s/u.test(source[i])) continue;
        s.characters++;
        if (a[i] !== b[i]) s.different++;
    }
    if (!process.env.DETAIL || label !== "first") return;
    for (const [start,end,kind] of expected) {
        if (a[start] === b[start]) continue;
        const key = source.slice(start,end)+" "+a[start]+"→"+kind;
        counts[key] = (counts[key]??0)+1;
    }
}
const gallery = Array.from(file("src/examples.ts").matchAll(/from "(.*?\.yu)\?raw"/g),
    ([,path]) => resolve(root,"src",path));
for (const path of gallery) {
    const source = file(path);
    const spans = full(source);
    compare("baseline",source,baseline(source),spans);
    compare("first",source,draft(source),spans);
    const first = spans.find(([, , kind]) => kind === "number");
    if (!first) continue;
    const edited = source.slice(0,first[1]) + "1" + source.slice(first[1]);
    const reference = full(edited);
    compare("edit-baseline",edited,baseline(edited),reference);
    compare("edit",edited,draft(edited,{source,spans}),reference);
}
// Keep numbered examples separate. Exclude the effect handler in the gallery.
for (const name of readdirSync("examples").sort()) {
    if (!/^(0[1-9]|1[0-9]|20)_.*\.yu$/.test(name)) continue;
    const path = resolve("examples", name);
    if (gallery.includes(path)) continue;
    const source = file(path);
    const spans = full(source);
    compare("other-baseline",source,baseline(source),spans);
    compare("other-first",source,draft(source),spans);
}
console.table(stats);
if (process.env.DETAIL) console.log(Object.entries(counts).sort((a,b)=>b[1]-a[1]).slice(0,45));
