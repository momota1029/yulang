// Run the bundled webview against the native typesetter in Chromium.
// Only VS Code's file and message APIs are substituted. No user profile.
import {createRequire,registerHooks} from "node:module";
import {manuscript, red, slide} from "./figures.mjs";
import {readFileSync,writeFileSync} from "node:fs";
import {join,resolve} from "node:path";
import {fileURLToPath} from "node:url";
import assert from "node:assert/strict";
import {frameMap} from "../src/paper.mjs";
const {chromium} = createRequire(new URL("../../../web/playground/package.json",import.meta.url))("playwright-core");
const dir = fileURLToPath(new URL("../dist/",import.meta.url));
const original = readFileSync(new URL("../../../examples/yumark_structure/main.yu",import.meta.url),"utf8").replaceAll("\r\n","\n");
const browser = await chromium.launch({executablePath:process.env.CHROMIUM});
const page = await browser.newPage({viewport:{width:936,height:942}});
const errors = [];
page.setDefaultTimeout(10000);
page.on("pageerror",e => { errors.push(e); console.error(e); });
page.on("console",m => { if (m.type()==="error") console.error(m.text()); });
let drafts = 0, firstBook;
let onMessage, changed, saved, dispose, html, map, info, text = original;
const noop = () => ({dispose(){}});
const uri = fsPath => ({fsPath,path:fsPath,scheme:"file",toString:()=>fsPath});
const fixture = manuscript();
let figureChanged;
let saveTo=uri(join(fixture.dir,"chart.pdf"));
const warnings=[];
const doc = {uri:uri(resolve(fixture.dir,"main.yu")),getText:r=>r ? text.slice(at(r.start),at(r.end)) : text,isDirty:true};
const watcher = {onDidChange:f=>{figureChanged=f;return noop();},onDidCreate:noop,onDidDelete:noop,dispose:noop};
const at = ({line,column}) => text.split("\n").slice(0,line).join("\n").length+(line ? 1 : 0)+column;
const webview = {
    asWebviewUri:path=>"http://desk/"+path.fsPath.slice(dir.length),
    cspSource:"http://desk",
    onDidReceiveMessage:f=>{onMessage=f; return noop();},
    set html(value) { html=value; },
    async postMessage(msg) {
        if (msg.kind==="spelling") ++drafts;
        if (msg.kind==="frame") map=frameMap(map,msg);
        if (msg.kind==="book") { info=msg.info; firstBook ??= msg; }
        if (msg.kind==="error") console.error(msg.message);
        await page.evaluate(m=>window.dispatchEvent(new MessageEvent("message",{data:m})),msg);
    },
};
globalThis.api = {
    window:{
        showSaveDialog:()=>saveTo, showErrorMessage:message=>warnings.push(message), setStatusBarMessage:noop,
        createWebviewPanel:()=>({webview,onDidChangeViewState:noop,onDidDispose:f=>{dispose=f;}})},
    workspace:{
        textDocuments:[doc],fs:{readDirectory:()=>[],writeFile:(file,bytes)=>writeFileSync(file.fsPath,bytes)},createFileSystemWatcher:()=>watcher,
        onDidChangeTextDocument:f=>{changed=f; return noop();},onDidCloseTextDocument:noop,
        onDidSaveTextDocument:f=>{saved=f; return noop();},getConfiguration:()=>({get:(_,value)=>value}),
        openTextDocument:()=>doc,
        applyEdit({edits}) {
            for (const [a,b,value] of edits.sort((l,r)=>r[0]-l[0])) text=text.slice(0,a)+value+text.slice(b);
            changed({document:doc,contentChanges:edits});
            return true;
        },
    },
};
const mock = `export const {window,workspace}=globalThis.api, env={language:"ja"}, ViewColumn={}, FileType={File:1},
 Uri={file:globalThis.uri,joinPath:(base,s)=>globalThis.uri(globalThis.join(base.fsPath,s))},
 languages={createDiagnosticCollection:()=>({dispose(){},clear(){}}),onDidChangeDiagnostics:()=>({dispose(){}}),getDiagnostics:()=>[]};
 export class RelativePattern {}
 export class Position { constructor(line,column){Object.assign(this,{line,column});} }
 export class Range {constructor(start,end){Object.assign(this,{start,end});}}
 export class WorkspaceEdit { edits=[]; replace(file,r,t){this.edits.push([globalThis.at(r.start),globalThis.at(r.end),t]);} }`;
Object.assign(globalThis,{uri,join,at});
registerHooks({resolve:(name,ctx,next)=>name==="vscode" ?
    {shortCircuit:true,url:"data:text/javascript,"+encodeURIComponent(mock)}:next(name,ctx)});
try {
    const {openPreview}=await import("../src/preview.mjs");
    const preview=openPreview(dir,doc.uri,1,noop);
    await page.route("http://desk/**",route=>{
        const path=new URL(route.request().url()).pathname.slice(1);
        return route.fulfill(path ? {path:join(dir,path)} : {contentType:"text/html",body:html});
    });
    await page.exposeFunction("toHost",m=>{onMessage(m);});
    await page.addInitScript(()=>{window.acquireVsCodeApi=()=>({postMessage:m=>window.toHost(m)});});
    await page.goto("http://desk/");
    await page.locator("#pdf:enabled").waitFor();
    await webview.postMessage({...firstBook,literalCommands:2});
    const footer = page.locator("footer");
    assert.match(await footer.textContent(),/TeX 命令 2 件|TeX commands in text: 2/);
    if (process.env.CAPTURE_WARNINGS) await page.screenshot({path:process.env.CAPTURE_WARNINGS});
    await webview.postMessage(firstBook);
    assert.doesNotMatch(await footer.textContent(),/TeX 命令|TeX commands/);
    const prefix=text.slice(0,text.indexOf("厚さを")).split("\n");
    api.window.activeTextEditor={document:doc,selection:{active:{line:prefix.length-1,column:prefix.at(-1).length}}};
    saved(doc);
    await page.locator("#source-mark").waitFor();
    if (process.env.CAPTURE_FOLLOW) await page.screenshot({path:process.env.CAPTURE_FOLLOW});
    await page.locator("#edit").click();
    const canvas=page.locator("#paper canvas").first();
    const pixels=()=>canvas.evaluate(c=>c.toDataURL());
    const input=page.locator("#input");
    async function click(needle,kind) {
        const start=Buffer.byteLength(text.slice(0,text.indexOf(needle)));
        const entry=map.entries.find(e=>e.kind===kind && e.source.start===start);
        assert.ok(entry,needle);
        const p=entry.placement;
        const box=await canvas.boundingBox();
        await page.mouse.click(box.x+(p.left*.8+p.right*.2)*box.width/info.width,
            box.y+(p.top+p.bottom)*.5*box.height/info.height);
        await page.locator(".paper-caret").waitFor();
    }
    await click("厚さを","literal");
    const before=await pixels();
    const ime=await page.context().newCDPSession(page);
    await ime.send("Input.imeSetComposition",{text:"紙の",selectionStart:2,selectionEnd:2});
    await page.waitForTimeout(200);
    assert.equal(text,original);
    assert.ok(before!==await pixels(),"composition must change canvas pixels");
    await ime.send("Input.insertText",{text:"紙の"});
    await page.waitForTimeout(500);
    assert.equal(text,original.replace("厚さを","紙の厚さを"));
    await page.locator("#pdf:enabled").waitFor();
    const caret=page.locator(".paper-caret");
    const initial=await caret.boundingBox();
    await page.keyboard.press("ArrowDown");
    await page.waitForFunction(y=>document.querySelector(".paper-caret")?.getBoundingClientRect().top > y, initial.y);
    await page.keyboard.press("ArrowUp");
    await page.keyboard.press("Shift+ArrowRight");
    await page.locator(".paper-range").first().waitFor();
    await click("$0.1$","embedding");
    await page.locator(".paper-inline").first().waitFor();
    if (process.env.CAPTURE) await page.screenshot({path:process.env.CAPTURE});
    await page.keyboard.press("ArrowRight");
    await page.keyboard.insertText("2");
    await page.waitForTimeout(500);
    assert.match(text,/\$02\.1\$/);
    assert.equal(await input.inputValue(),text);
    assert.ok(drafts>0,"the open equation must use native draft layout");
    await page.keyboard.press("Escape");
    await page.locator(".paper-inline").first().waitFor({state:"detached"});
    await page.locator("#pdf:enabled").waitFor();
    await click("ミリ","literal");
    await page.keyboard.type("abc",{delay:9});
    await page.waitForTimeout(380);
    assert.ok(text.includes("abcミリ"));
    await page.keyboard.press("Control+z");
    await page.waitForTimeout(380);
    assert.ok(!text.includes("abcミリ"));
    text=readFileSync(new URL("../../../examples/yumark_slides/main.yu",import.meta.url),"utf8").replaceAll("\r\n","\n");
    changed({document:doc,contentChanges:[{}]});
    const handle=page.locator(".handle").first();
    await handle.locator("svg").waitFor();
    if (process.env.CAPTURE_SLIDE) await page.screenshot({path:process.env.CAPTURE_SLIDE});
    await handle.waitFor();
    await click("三つの点","literal");
    await page.keyboard.insertText("この");
    await page.waitForTimeout(500);
    assert.ok(text.includes("この三つの点"));
    const box=await handle.boundingBox();
    await page.mouse.move(box.x+12,box.y+12);
    await page.mouse.down();
    await page.mouse.move(box.x-18,box.y+27,{steps:5});
    await page.mouse.up();
    await page.waitForTimeout(500);
    assert.ok(!text.includes("x=420, y=90"));
    // A figure must be painted in the placement, not as an opaque box.
    // Updating the file alone should invalidate the cached canvas.
    text=slide;
    changed({document:doc,contentChanges:[{}]});
    const center = expected => page.waitForFunction(color => {
        const c = document.querySelector("#paper canvas");
        const x = Math.round(c.width*205.5/498.897638), y = Math.round(c.height*140/280.629921);
        const pixel = c.getContext("2d").getImageData(x,y,1,1).data;
        return color.every((v,i) => Math.abs(pixel[i]-v) < 3);
    }, expected);
    await center([16,150,118]);
    if (process.env.CAPTURE_FIGURES) await page.screenshot({path:process.env.CAPTURE_FIGURES});
    const exporting=preview.exportPdf();
    // Deliver a sibling event after the dialog and before the PDF reply.
    await Promise.resolve();
    figureChanged(uri(join(fixture.dir,"unrelated.pdf")));
    await exporting;
    assert.deepEqual(warnings,[]);
    const figure=readFileSync(saveTo.fsPath);
    assert.equal(figure.subarray(0,5).toString(),"%PDF-");
    writeFileSync(fixture.file,red);
    figureChanged(uri(fixture.file));
    await center([233,55,64]);
    // Open the original teal slide as a single-page figure. Its bitmap is
    // only for display. The final document must retain the PDF form.
    text=String.raw`use std::mark::format::*
use std::mark::article::*
use std::mark::print::*

write_article manuscript::get()

...

# Figures

\graphic(width=70,"chart.pdf")
`;
    changed({document:doc,contentChanges:[{}]});
    await page.waitForFunction(()=>{
        const c=document.querySelector("#paper canvas");
        const pixels=c.getContext("2d").getImageData(0,0,c.width,c.height).data;
        let matches=0;
        for (let i=0;i<pixels.length;i+=16) {
            if (pixels[i]===16 && pixels[i+1]===150 && pixels[i+2]===118 && ++matches>500)
                return true;
        }
        return false;
    });
    await preview.exportPdf();
    assert.equal(warnings.length,1);
    assert.match(warnings.pop(),/別の保存先/);
    assert.deepEqual(readFileSync(saveTo.fsPath),figure);
    saveTo=uri(join(fixture.dir,"paper.pdf"));
    await preview.exportPdf();
    assert.match(readFileSync(saveTo.fsPath,"latin1"),/\/Form\b/);
    if (process.env.CAPTURE_PDF) await page.screenshot({path:process.env.CAPTURE_PDF});
    // The two labels have the same number of glyphs. Recolouring the
    // vertical run exercises repaint of both ends away from its baseline.
    text=String.raw`use std::mark::format::*
use std::mark::article::*
use std::mark::drawing::*
use std::mark::print::*

write_article manuscript::get()

...

\drawing(15000,12000,{
    text_at(turn=-90, ink=ink(188,24,99), pt(3000,6000), "Temperature")
    text_at(ink=ink(7,106,159), pt(9000,6000), "Horizontal")
})
`;
    const labels = async red => {
        changed({document:doc,contentChanges:[{}]});
        await page.waitForFunction(red=>{
            const c=document.querySelector("#paper canvas");
            const pixels=c.getContext("2d").getImageData(0,0,c.width,c.height).data;
            const a=[c.width,c.height,0,0], b=a.slice();
            for (let i=0;i<pixels.length;i+=4) {
                let bounds;
                if (pixels[i+1]===24 && pixels[i+2]===99) {
                    if (pixels[i]!==red) return false;
                    bounds=a;
                } else if (pixels[i]===7 && pixels[i+1]===106 && pixels[i+2]===159) bounds=b;
                else continue;
                const x=i/4%c.width, y=Math.floor(i/4/c.width);
                bounds[0]=Math.min(bounds[0],x);
                bounds[1]=Math.min(bounds[1],y);
                bounds[2]=Math.max(bounds[2],x);
                bounds[3]=Math.max(bounds[3],y);
            }
            return a[2]>a[0] && b[3]>b[1] && a[3]-a[1]>4*(a[2]-a[0]) && b[2]-b[0]>4*(b[3]-b[1]);
        }, red);
    };
    await labels(188);
    text=text.replace("188,24,99", "99,24,99");
    await labels(99);
    text=readFileSync(new URL("../../../examples/yumark_graphics/comparison.yu",import.meta.url),"utf8");
    changed({document:doc,contentChanges:[{}]});
    await page.waitForFunction(()=>{
        const c=document.querySelector("#paper canvas");
        const pixels=c.getContext("2d").getImageData(0,0,c.width,c.height).data;
        let count=0;
        for (let i=0;i<pixels.length;i+=4) {
            if (pixels[i]===16 && pixels[i+1]===87 && pixels[i+2]===148 && ++count>100) return true;
        }
        return false;
    });
    if (process.env.CAPTURE_PLOT) await page.screenshot({path:process.env.CAPTURE_PLOT});
    assert.deepEqual(warnings,[]);
    assert.deepEqual(errors,[]);
    console.log("Turned labels, incremental repaint and a framed plot passed");
    console.log("Live PNG replacement, PDF preview, input preservation and vector export passed");
    console.log("Webview native preview, IME, caret, vertical move, selection, equation draft, undo, slide typing and placement passed");
} finally {
    dispose?.();
    fixture.dispose();
    await browser.close();
}
