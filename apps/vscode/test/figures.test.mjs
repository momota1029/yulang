import test from "node:test";
import assert from "node:assert/strict";
import {readFileSync, unlinkSync, writeFileSync, symlinkSync} from "node:fs";
import {join} from "node:path";
import {fileURLToPath} from "node:url";
import {startEngine} from "../src/engine.mjs";
import {figureName, measureFigures, pdfBytes, previewBytes} from "../src/figures.mjs";
import {manuscript, red, slide, teal} from "./figures.mjs";

const dist = fileURLToPath(new URL("../dist/",import.meta.url));
const t = (ja,en) => en;
const signal = () => new AbortController().signal;

test("the editor accepts only sibling figure names", () => {
    for (const s of ["図 1.png", "chart-二_3.Pdf", "m.jpeg", "A.b.JPG"]) assert(figureName(s));
    for (const s of ["../f.png","folder/f.png","a\\b.png",".f.png"," f.jpg","a.png.txt",
        "C:plot.png","a.png\n","A".repeat(252)+".png","file:///root.png","NUL.jpg"]) assert(!figureName(s));
});

test("a missing or replaced sibling can be retried without restarting the engine", async tcase => {
    const {dir,file,dispose} = manuscript();
    tcase.after(dispose);
    const engine = startEngine(dist,"main.yu",assert.fail);
    tcase.after(engine.dispose);
    const build = (revision,changes) => engine.request({op:"build",revision,changes,english:true});
    const save = (revision,check=()=>{}) => pdfBytes(engine,revision,dir,check,t);
    assert.equal((await build(1,{"main.yu":slide})).error,undefined);
    assert.deepEqual(await previewBytes(dist,dir,"図 1.png",signal(),t),teal);
    const first = await save(1);
    assert.equal(first.subarray(0,5).toString(),"%PDF-");
    assert.match(first.toString("latin1"),/\/Image\b/);
    unlinkSync(file);
    await assert.rejects(save(1),/図 1.png/);
    writeFileSync(file,red);
    await assert.rejects(save(1,name=>{if (name) throw Error("changed");}),/changed/);
    assert.notDeepEqual(await save(1),first);
    writeFileSync(file,teal);
    assert.deepEqual(await save(1),first);
    const pdf = join(dir,"chart.pdf");
    writeFileSync(pdf,first);
    const preview = await previewBytes(dist,dir,"chart.pdf",signal(),t);
    assert.equal(preview.subarray(1,4).toString(),"PNG");
    const files = new Map([["main.yu",String.raw`use std::mark::format::*
use std::mark::article::*
use std::mark::print::*
write_article manuscript::get()

...

\graphic(width=40,"chart.pdf")

\graphic(width=20,"図 1.png")
`]]);
    const cache = new Map();
    await measureFigures(dist,dir,files,cache,signal(),t);
    const sizes = JSON.parse(files.get(".yumark-media"));
    assert.deepEqual(sizes["図 1.png"],[3,1]);
    const [w,h] = sizes["chart.pdf"];
    assert(Math.abs(w/h-16/9)<0.01);
    const frame = await build(2,Object.fromEntries(files));
    assert.equal(frame.error,undefined);
    const second = await save(2);
    assert.match(second.toString("latin1"),/\/Form\b/);
    assert.deepEqual(readFileSync(pdf),first);
    files.set("main.yu",slide);
    await measureFigures(dist,dir,files,cache,signal(),t);
    assert.equal(cache.size,0);
    assert(!files.has(".yumark-media"));
});

test("do not follow a linked figure", {skip:process.platform === "win32"}, async tc => {
    const {dir,file,dispose} = manuscript();
    tc.after(dispose);
    symlinkSync(file,join(dir,"link.png"));
    await assert.rejects(previewBytes(dist,dir,"link.png",signal(),t),/link.png/);
});

test("pass original JPEG bytes through to the webview and exported PDF", async tc => {
    const {dir,dispose} = manuscript();
    tc.after(dispose);
    const engine = startEngine(dist,"main.yu",assert.fail);
    tc.after(engine.dispose);
    // Solid, 3 by 2 pixels, without EXIF.
    const jpeg = Buffer.from("/9j/4AAQSkZJRgABAQAAAQABAAD/2wBDAAMCAgICAgMCAgIDAwMDBAYEBAQEBAgGBgUGCQgKCgkICQkKDA8MCgsOCwkJDRENDg8QEBEQCgwSExIQEw8QEBD/2wBDAQMDAwQDBAgEBAgQCwkLEBAQEBAQEBAQEBAQEBAQEBAQEBAQEBAQEBAQEBAQEBAQEBAQEBAQEBAQEBAQEBAQEBD/wAARCAACAAMDAREAAhEBAxEB/8QAFAABAAAAAAAAAAAAAAAAAAAABv/EABQQAQAAAAAAAAAAAAAAAAAAAAD/xAAVAQEBAAAAAAAAAAAAAAAAAAAFCP/EABQRAQAAAAAAAAAAAAAAAAAAAAD/2gAMAwEAAhEDEQA/AAhNKj//2Q==","base64");
    const name = "chart.JPEG";
    const path = join(dir,name);
    const changes = {"main.yu":slide.replace("図 1.png",name)};
    assert.equal((await engine.request({op:"build",revision:1,english:true,changes})).error,undefined);
    writeFileSync(path,teal);
    await assert.rejects(previewBytes(dist,dir,name,signal(),t),/chart.JPEG/);
    await assert.rejects(pdfBytes(engine,1,dir,()=>{},t));
    writeFileSync(path,jpeg);
    assert.deepEqual(await previewBytes(dist,dir,name,signal(),t),jpeg);
    const pdf = await pdfBytes(engine,1,dir,()=>{},t);
    assert(pdf.includes(jpeg));
});
