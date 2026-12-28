import test from "node:test";
import assert from "node:assert/strict";
import {mkdtemp, mkdir, readdir, readFile, rm, writeFile} from "node:fs/promises";
import {tmpdir} from "node:os";
import {join} from "node:path";
import {fileURLToPath} from "node:url";
import {startEngine} from "../src/engine.mjs";
import {pdfBytes, previewBytes} from "../src/figures.mjs";
import {originalOffset, originalPosition, texProjection, texSession} from "../src/tex-preview.mjs";
import {teal} from "./figures.mjs";

const dist = fileURLToPath(new URL("../dist/",import.meta.url));
const tr = (ja,en) => en;

test("source search stays on UTF-8 boundaries across BOM and CRLF", () => {
    const text = "\uFEFF測度\r\n𝑎を考える。\r\n";
    for (const [line,character] of [[0,0],[0,1],[1,0],[1,2],[1,3],[2,0]]) {
        const offset = originalOffset(text,{line,character});
        assert.deepEqual(originalPosition(text,offset),[line,character]);
    }
    const data = {status:"preview", draft:"main.yu", files:{"main.yu":"ABC"},
        originals:{"../other.tex":"ABC","main.tex":"ABC"}, images:{}, inputs:[],
        spans:{"../other.tex":[[0,3,0,3]],"main.tex":[[0,3,0,3]]}};
    const p = texProjection(data,"view.yu");
    assert.equal(p.literalCommands,undefined);
    assert.equal(texProjection({...data,literal_commands:3},"view.yu").literalCommands,3);
    assert.equal(p.inverse(1,2).path,"main.tex");
    assert.equal(p.inverse(-1,0),undefined);
    assert.equal(p.inverse(2,15),undefined);
    assert.equal(p.forward("../other.tex",{line:0,character:1}),undefined);
});

test("an input reveals the child, while inverse search stays in its body", () => {
    const main = "% 日本語\r\n\\input{part}";
    const call = Buffer.byteLength("% 日本語\r\n");
    const data = {status:"preview",draft:"main.yu",files:{"main.yu":"A proof."},
        inputs:["main.tex","part.tex"],images:{},
        originals:{"main.tex":main,"part.tex":"proof."},spans:{"part.tex":[[0,6,2,8]]},
        includes:{"main.tex":[[call,Buffer.byteLength(main),2,8]]}};
    const p=texProjection(data,"view.yu");
    assert.equal(p.forward("main.tex",{line:1,character:8}),2);
    assert.equal(p.forward("main.tex",{line:0,character:2}),undefined);
    assert.deepEqual(p.inverse(2,7),{path:"part.tex",text:"proof.",start:[0,0],end:[0,5]});
    delete data.includes;
    assert.equal(texProjection(data,"view.yu").forward("main.tex",{line:1,character:8}),undefined);
});

test("live TeX preview uses dirty buffers, real figures and split-file forward/inverse search",
    {skip:!process.env.FUZUKUE_SYNC_SERVER}, async t => {
    const root = await mkdtemp(join(tmpdir(),"Yumark preview "));
    t.after(() => rm(root,{force:true,recursive:true}));
    const uri = file => ({scheme:"file",fsPath:join(root,file)});
    const main = String.raw`\documentclass{amsart}
\usepackage{graphicx}
\newcommand{\R}{\mathbb{R}}
\title{Working paper}
\begin{document}
\maketitle
First paragraph.
\newpage
\input{parts/proof}
\includegraphics[width=20mm]{graph.png}
\end{document}
`;
    const part = "Here is the new argument for $x^2$ in $\\R$.";
    await mkdir(join(root,"parts"));
    await writeFile(join(root,"main.tex"),main);
    await writeFile(join(root,"parts/proof.tex"),"Original.");
    await writeFile(join(root,"graph.png"),teal);
    const workspace = {
        textDocuments:[
            {isDirty:true,uri:uri("parts/proof.tex"),getText:()=>part},
            {isDirty:true,uri:uri("main.tex"),getText:()=>main.replace("Working","Draft")},
            {isDirty:true,uri:uri("../ignored.tex"),getText:()=>assert.fail("unrelated buffer")},
        ],
        getWorkspaceFolder:()=>({uri:uri("")}),
        getConfiguration:()=>({get:()=>undefined}),
    };
    const session = texSession(workspace,uri("parts/proof.tex"),"proof.yu");
    const projected = await session.project();
    assert.ok(session.watches(uri("parts/proof.tex")) && session.watches(uri("main.tex")));
    assert.ok(!session.watches(uri("elsewhere.tex")));
    const draft = projected.files.get("proof.yu");
    assert.match(draft,/Draft paper/);
    assert.match(draft,/new argument/);
    const start = projected.forward("parts/proof.tex",{line:0,character:part.indexOf("argument")});
    assert.equal(Buffer.from(draft).subarray(start,start+8).toString(),"argument");
    assert.deepEqual(projected.inverse(start,start+8),{
        path:"parts/proof.tex", start:[0,part.indexOf("argument")],
        end:[0,part.indexOf("argument")+8], text:part,
    });
    const command = part.indexOf("\\R");
    const use = projected.forward("parts/proof.tex",{line:0,character:command+1});
    assert.equal(Buffer.from(draft).subarray(use,use+5).toString(),"bb(R)");
    assert.deepEqual(projected.inverse(use+3,use+4),{
        path:"parts/proof.tex", start:[0,command], end:[0,command+2], text:part,
    });
    const engine = startEngine(dist,"proof.yu",()=>{});
    t.after(()=>engine.dispose());
    const build = await engine.request({op:"build",revision:1,changes:Object.fromEntries(projected.files),english:true});
    assert.ok(!build.error,JSON.stringify(build.error));
    const {hit} = await engine.request({op:"locate",file:"proof.yu",revision:1,offset:start});
    assert.equal(hit.placement.page,1);
    const input = projected.forward("main.tex",{line:8,character:3});
    assert.equal(Buffer.from(draft).subarray(input,input+4).toString(),"Here");
    const opened = await engine.request({op:"locate",file:"proof.yu",revision:1,offset:input});
    assert.equal(opened.hit.placement.page,1);
    assert.equal(projected.inverse(input,input+4).path,"parts/proof.tex");
    assert.equal(projected.images.size,1);
    const [image] = projected.images.keys();
    const png = await previewBytes(dist,projected.images,image,new AbortController().signal,tr);
    assert.deepEqual(png.subarray(1,4).toString(),"PNG");
    const pdf = await pdfBytes(engine,1,projected.images,()=>{},tr);
    assert.equal(pdf.subarray(0,4).toString(),"%PDF");
    assert.equal(await readFile(join(root,"main.tex"),"utf8"),main);
    assert.equal(await readFile(join(root,"parts/proof.tex"),"utf8"),"Original.");
    assert.deepEqual((await readdir(root)).sort(),["graph.png","main.tex","parts"]);
});
