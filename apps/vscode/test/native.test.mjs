import test from "node:test";
import assert from "node:assert/strict";
import { readFileSync, readdirSync } from "node:fs";
import { fileURLToPath } from "node:url";
import { delta, normalize, position, startEngine } from "../src/engine.mjs";

import { frameMap, pageSession, replaceOnPage, panelEdits } from "../src/paper.mjs";

const dist = fileURLToPath(new URL("../dist/", import.meta.url));
const book = new URL("../../../examples/yumark_article/", import.meta.url);
function inputs() {
    return new Map(readdirSync(book).filter(name => name.endsWith(".yu")).map(name =>
        [name, normalize(readFileSync(new URL(name, book), "utf8"))]));
}

test("source ranges use normalized UTF-8 bytes and VS Code uses UTF-16 columns", () => {
    const text = normalize("\uFEFF序章\r\n𝑎は1\r\n");
    assert.equal(text, "序章\n𝑎は1\n");
    assert.deepEqual(position(text, Buffer.byteLength("序章\n𝑎は")), [1, 3]);
    const files = inputs();
    const next = new Map(files);
    next.delete("method.yu");
    next.set("main.yu", "");
    assert.deepEqual({...delta(files, next)}, {"method.yu": null, "main.yu": ""});
});

test("the live book shares the PDF layout and recovers after an invalid edit", async t => {
    const {request, dispose} = startEngine(dist, "main.yu", assert.fail);
    t.after(dispose);
    const files = inputs(), name = "introduction.yu", chapter = files.get(name);
    const build = (revision, changes) => request({op:"build",revision,changes,english:false});
    const view = (revision, base, reset) => request({op:"view",revision,first:0,end:2,base,reset});
    const pdf = revision => request({op:"pdf",revision});
    const first = await build(1, Object.fromEntries(files));
    assert.equal(first.error, undefined, JSON.stringify(first.error));
    assert.equal(JSON.parse(first.info).count, 2);
    const frame = await view(1);
    assert.ok(frame.paths.length);
    assert.ok(frame.links.some(p => p.page === 0 && p.to === 1));
    const printed = runs => runs.map(([, , , , text]) => text).join("");
    assert.match(printed(frame.selection[0]), /一ページの容量/);
    assert.match(printed(frame.selection[1]), /図3\.1/);
    assert.ok(frame.selection.flat().every(([x,y,size,width]) =>
        Number.isFinite(x+y) && size > 0 && width > 0));
    const original = JSON.parse(frame.view);
    const offset = Buffer.byteLength(chapter.slice(0,chapter.indexOf("一ページの容量")));
    const {hit} = await request({op:"locate",revision:1,file:name,offset});
    assert.equal(hit.file, name);
    assert.equal(hit.source.start, offset);
    assert.ok(original.map.entries.some(x => x.file === name && x.source.start === offset));
    const index = original.map.entries.findIndex(e => e.file === name && e.kind === "literal" && e.source.start === offset);
    const run = pageSession(frameMap(null,frame),files,index,1);
    assert.equal(run.file,name);
    const edit = replaceOnPage(run,{start:offset,end:offset+3,text:"二"});
    assert.equal(Buffer.from(run.value).subarray(offset,offset+3).toString(),"一");
    assert.equal(Buffer.from(edit.value).subarray(offset,offset+3).toString(),"二");
    assert.equal(replaceOnPage(run,{start:offset,end:offset+1,text:"二"}),undefined);
    assert.equal(pageSession(original.map,files,-1,1),undefined);
    const bytes = await pdf(1);
    assert.equal(bytes.subarray(0,5).toString(), "%PDF-");
    assert.ok(bytes.includes("LatinModernMath-Regular"));
    assert.equal((await view(1)).paths.length, 0);
    assert.equal((await view(1, undefined, true)).paths.length, frame.paths.length);

    const changed = chapter.replace("一ページの容量", "一ページの上限");
    const second = await build(2, {[name]:changed});
    assert.ok(JSON.parse(second.info).paragraphs > 0);
    const diff = await view(2,1);
    assert.ok(diff.patch);
    assert.match(printed(diff.selection[0]), /一ページの上限/);
    assert.equal(diff.selection[1], null);
    assert.deepEqual((await view(2)).selection, [diff.selection[0], frame.selection[1]]);
    const patch = JSON.parse(diff.view);
    const splice = (a, p) => a.slice(0,p.start).concat(p.items,a.slice(p.end));
    const latest = JSON.parse((await view(2)).view);
    assert.notDeepEqual(latest.pages, original.pages);
    assert.deepEqual(original.pages.map((a,i) => splice(a,patch.pages[i])), latest.pages);
    assert.deepEqual(splice(original.map.entries,patch.entries), latest.map.entries);
    assert.deepEqual(frameMap(original.map,diff).entries,latest.map.entries);
    assert.ok((await pdf(1)).error);

    const invalid = await build(3, {[name]:changed + "\n\\unknown_command()\n"});
    assert.equal(invalid.error[1], name);
    assert.ok((await pdf(2)).error);
    assert.ok((await view(2)).view);
    assert.ok((await build(4, {[name]:null})).error);
    await build(5, {[name]:chapter});
    assert.deepEqual(await pdf(5), bytes);
    assert.ok((await request({op:"view",revision:5,first:1,end:3})).error);
    for (const [revision, statement, expected] of [
        [6, "my stamp = (std::time::clock::now()).show\nsay stamp", /std::time::clock/],
        [7, 'say: std::io::file::read_text: std::text::path::of_bytes:std::text::str::to_bytes "missing.txt"', /std::io::file/],
    ]) {
        const source = files.get("main.yu").replace("write_article", statement + "\nwrite_article");
        const denied = await build(revision, {"main.yu":source});
        assert.match(denied.error, /unsupported-host-capability/);
        assert.match(denied.error, expected);
    }
});

test("paired equations and bibliography edits reach the exported paper", async t => {
    const {request, dispose} = startEngine(dist, "main.yu", assert.fail);
    t.after(dispose);
    const dir = new URL("../../../examples/yumark_paths/", import.meta.url);
    const files = Object.fromEntries(["main.yu", "census.yu", "refs.bib"].map(name =>
        [name, normalize(readFileSync(new URL(name, dir), "utf8"))]));
    const render = async (revision, changes) => {
        const result = await request({op:"build", revision, changes, english:false});
        assert.ok(!result.error, JSON.stringify(result.error));
        assert.equal(JSON.parse(result.info).count, 2);
        return request({op:"pdf", revision});
    };
    const original = await render(1, files);
    assert.equal(original.subarray(0,5).toString(), "%PDF-");
    const swapped = files["main.yu"].replace(/^(e &= .*) & (v &= .*)$/m, "$2 & $1");
    const second = await render(2, {"main.yu":swapped});
    assert.notDeepEqual(second, original);
    const bib = files["refs.bib"].replace("2009", "2010");
    assert.notDeepEqual(await render(3, {"refs.bib":bib}), second);
    assert.deepEqual(await render(4, {"main.yu":files["main.yu"], "refs.bib":files["refs.bib"]}), original);
});

test("the preview selects drawing labels and measures scalable fences and relations", async t => {
    const {request, dispose} = startEngine(dist, "main.yu", assert.fail);
    t.after(dispose);
    const render = async (revision, path) => {
        const text = normalize(readFileSync(new URL("../../../" + path, import.meta.url), "utf8"));
        const result = await request({op:"build", revision, changes:{"main.yu":text}, english:false});
        assert.ok(!result.error, JSON.stringify(result.error));
        return request({op:"view", revision, first:0, end:JSON.parse(result.info).count});
    };
    const gallery = await render(1, "examples/yumark_graphics/main.yu");
    assert.match(gallery.selection[0].map(run => run.at(-1)).join(""), /負なら反転/);
    const fences = await render(2, "notes/verification/yumark-fences.yu");
    assert.match(fences.selection.flat().map(run => run.at(-1)).join(""), /本文/);
    const relations = await render(3, "notes/verification/yumark-relations.yu");
    assert.match(relations.selection.flat().map(run => run.at(-1)).join(""), /比較/);
    const pdf = await request({op:"pdf", revision:3});
    assert.equal(pdf.subarray(0,5).toString(), "%PDF-");
});

test("release fonts render Japanese slides with script and calligraphic math",
    {skip: process.env.YUMARK_BUNDLE_NATIVE_FONTS !== "1"}, async t => {
        const {request, dispose} = startEngine(dist, "main.yu", assert.fail);
        t.after(dispose);
        const file = new URL("../../../scripts/release/portable-slide.yu", import.meta.url);
        const changes = {"main.yu": normalize(readFileSync(file, "utf8"))};
        const result = await request({op:"build", revision:1, changes, english:false});
        assert.ok(!result.error, JSON.stringify(result.error));
        assert.equal(JSON.parse(result.info).count, 1);
        const pdf = await request({op:"pdf", revision:1});
        assert.equal(pdf.subarray(0, 5).toString(), "%PDF-");
    });

test("edit slide text and a panel from the native frame in UTF-8 byte positions", async t => {
    const {request, dispose} = startEngine(dist, "main.yu", assert.fail);
    t.after(dispose);
    const source = normalize(readFileSync(new URL("../../../examples/yumark_slides/main.yu",import.meta.url),"utf8"));
    const build = (revision,text) => request({op:"build",revision,changes:{"main.yu":text},english:false});
    const info = JSON.parse((await build(1,source)).info);
    const map = frameMap(null,await request({op:"view",revision:1,first:0,end:2,reset:true}));
    const session = pageSession(map,new Map([["main.yu",source]]),0,5);
    const start = map.entries[0].source.start;
    const title = {start,end:start+Buffer.byteLength(info.slides[0].title)};
    assert.equal(replaceOnPage(session,{start:0,end:1,text:"x"}),undefined);
    assert.equal(replaceOnPage(session,{...title,text:"曲線"}).value,
        source.replace(info.slides[0].title,"曲線"));
    const moved = panelEdits(info,source,0,350,110);
    assert.equal(moved.length,2);
    assert.equal(panelEdits(info,source,0,650,110),undefined);
    assert.equal(panelEdits(info,source,0,350,NaN),undefined);
    assert.equal(panelEdits(info,source,9,350,110),undefined);
    const titleText = "曲線の描き方";
    let bytes = Buffer.from(source);
    for (const {start,end,text} of moved.concat({...title,text:titleText}).sort((a,b) => b.start-a.start)) {
        bytes = Buffer.concat([bytes.subarray(0,start),Buffer.from(text),bytes.subarray(end)]);
    }
    const next = JSON.parse((await build(2,bytes.toString())).info);
    assert.equal(next.slides[0].title,titleText);
    assert.equal(next.area.panels[0].x,350);
    assert.equal(next.area.panels[0].y,110);
    const computed = JSON.parse((await build(3,source.replace("x=420","x=210+210"))).info);
    assert.equal(panelEdits(computed,source,0,350,110),undefined);
});

test("paper edits stay inside mapped text across a burst and protect hidden source", () => {
    const session = {file:"a.yu",value:"my x\n一\n二\\hidden 三",ranges:[
        {start:5,end:8},{start:9,end:12},{start:20,end:23}]};
    const merged = replaceOnPage(session,{start:8,end:9,text:"と"});
    assert.equal(merged.value,"my x\n一と二\\hidden 三");
    assert.equal(replaceOnPage(merged,{start:5,end:22,text:""}),undefined);
    const next = replaceOnPage(merged,{start:22,end:25,text:"三四"});
    assert.equal(next.value,"my x\n一と二\\hidden 三四");
    assert.equal(replaceOnPage(next,{start:-1,end:0,text:"X"}),undefined);
    assert.equal(replaceOnPage(next,{start:14,end:14,text:"\r"}),undefined);
});
