import test from "node:test";
import assert from "node:assert/strict";
import { mkdtemp, mkdir, readFile, rm, symlink, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { basename, dirname, join, resolve } from "node:path";
import { setTimeout as wait } from "node:timers/promises";
import { findServer, invoke, jumpToPair, subscriptions, synchronize, unsaved } from "../src/sync.mjs";

const root = resolve("Shared 論文 1");
const file = join(root, "main.yu");
const uri = (fsPath, scheme = "file") => ({ scheme, fsPath, toString: () => scheme + ":" + fsPath });
const ready = {
    status: "ready", ticket: "checked-inputs", plan: "checked-output",
    inputs: ["main.tex", "main.yu", "chapters/test.tex", "style.sty"],
    files: [{ path: "main.yu" }, { path: "main.yu.bib" }],
};
const guard = () => {};
const clone = value => JSON.parse(JSON.stringify(value));

test("incoming updates include the observed version at both stages and cannot start a pair", async () => {
    const requests = [];
    const result = await synchronize({
        root, file, pairedOnly: true, follow: "saved", guard,
        call: async r => { requests.push(clone(r)); return r.action ? {status:"applied"} : ready; },
    });
    assert.equal(result.status, "applied");
    const plan = {root, path:"main.yu", choices:[], paired_only:true, follow:"saved"};
    assert.deepEqual(requests, [plan, {...plan, action:"apply", ticket:ready.ticket, plan:ready.plan}]);
});

test("edits in split files and generated outputs block publication, including during preview", async () => {
    const dirty = name => ({uri:uri(join(root,name)), isDirty:true});
    const docs = [dirty("irrelevant.tex"), {uri:uri(file,"yumark-sync"), isDirty:true}];
    assert.equal(unsaved(docs, ready, root), undefined);
    for (const name of ["chapters/test.tex", "style.sty", "main.yu.bib"]) {
        const edited = dirty(name);
        assert.equal(unsaved([...docs, edited], ready, root), edited);
    }
    let calls = 0;
    const args = {
        root, file, call: async () => { calls++; return ready; },
        guard: state => { if (unsaved(docs, state, root)) throw Error("unsaved"); },
    };
    assert.equal(await synchronize({...args, inspect: async () => false}), undefined);
    await assert.rejects(synchronize({...args, inspect: async () => {
        docs.push(dirty("chapters/test.tex")); return true;
    }}), /unsaved/);
    assert.equal(calls, 2);
    await assert.rejects(synchronize({...args, file:resolve(root, "..", "other.tex")}), /作業フォルダ外/);
    assert.equal(calls, 2);
});

test("conflict choices are per hunk, cancellable and tied to the server ticket", async () => {
    const conflict = {status:"conflict", ticket:ready.ticket, conflicts:[{index:0}, {index:1}]};
    const args = {root, file, guard, call:async () => conflict};
    assert.equal(await synchronize(args), conflict);
    assert.equal(await synchronize({...args, choose:c => c.index ? undefined : "tex"}), undefined);
    let n = 0;
    const result = await synchronize({...args, choose:c => c.index ? "yumark" : "tex", call:async req => {
        n++;
        if (n === 1) return conflict;
        assert.deepEqual(req.choices, ["tex", "yumark"]);
        assert.equal(req.ticket, conflict.ticket);
        if (n === 2) return ready;
        assert.equal(req.action, "apply");
        return {status:"applied"};
    }});
    assert.equal(result.status, "applied");
    assert.equal(n, 3);
});

test("directory subscriptions survive replacements, settle a batch once and release closed projects", async t => {
    const root = await mkdtemp(join(tmpdir(), "yumark 原稿 "));
    t.after(() => rm(root, {recursive:true, force:true}));
    await mkdir(join(root, "chapters"));
    const opened = [uri(join(root, "main.yu")), uri(join(root, "main.tex"))];
    const watchers = new Map(), checked = [];
    const context = {subscriptions:[]};
    const inert = () => ({ dispose() {} });
    const workspace = {
        textDocuments: opened.map(uri => ({uri})),
        onDidOpenTextDocument: inert, onDidCloseTextDocument: inert, onDidChangeConfiguration: inert,
        createFileSystemWatcher({dir}) {
            const watcher = {
                onDidChange(cb) { this.change = cb; }, onDidDelete(cb) { this.remove = cb; },
                onDidCreate(cb) { this.create = cb; }, dispose() { watchers.delete(dir); },
            };
            watchers.set(dir, watcher);
            return watcher;
        },
    };
    const window = {onDidChangeActiveTextEditor:inert, onDidChangeWindowState:inert};
    class RelativePattern { constructor(dir) { this.dir = dir; } }
    const sub = subscriptions({workspace, window, RelativePattern}, context, (u,mode) => checked.push([basename(u.fsPath),mode]));
    t.after(() => context.subscriptions.forEach(item => item.dispose()));
    for (const u of opened) await sub.track(u, root, ready.inputs);
    assert.equal(watchers.size, 2);
    await wait(780);
    assert.equal(checked.length, 2);
    checked.length = 0;
    sub.close(opened[1]);
    const chapter = join(root, "chapters", "test.tex");
    const watcher = watchers.get(dirname(chapter));
    assert.ok(watcher, "retain the spelling of the watched directory");
    const event = uri(process.platform === "win32" ? chapter.toUpperCase() : chapter);
    watcher.remove(event);
    watcher.create(event);
    watcher.change(uri(join(root,"chapters","unrelated.tex")));
    await wait(780);
    assert.deepEqual(checked, [["main.yu","follow"]]);
    const late = ["main.yu", "generated/values/plot.png", "generated/values/rows.inc"];
    await sub.track(opened[0], root, late);
    assert.equal(watchers.size, 1);
    await wait(780);
    checked.length = 0;
    const child = join(root, "generated");
    await mkdir(child);
    watchers.get(root).create(uri(child));
    await wait(780);
    assert.deepEqual(checked, [["main.yu","follow"]]);
    await sub.track(opened[0], root, late);
    assert.ok(watchers.has(child));
    await mkdir(join(child, "values"));
    await sub.track(opened[0], root, late);
    assert.ok(watchers.has(join(child,"values")));
    assert.ok(!watchers.has(child));
    await symlink(child, join(root, "alias"), "junction");
    await sub.track(opened[0], root, ["main.yu","main.tex","alias/values/plot.png"]);
    assert.equal(watchers.size, 1);
    const closing = sub.track(opened[0], root, late);
    sub.close(opened[0]);
    await closing;
    assert.equal(watchers.size, 0);
});

test("the helper is resolved from an explicit absolute path or the installed application", async t => {
    const home = await mkdtemp(join(tmpdir(), "yumark test "));
    t.after(() => rm(home, {recursive:true, force:true}));
    const binary = join(home, ".local", "bin", "fuzukue-v3-server" + (process.platform === "win32" ? ".exe" : ""));
    await mkdir(dirname(binary), {recursive:true});
    await writeFile(binary, "");
    assert.equal(await findServer("", {}, home), binary);
    assert.equal(await findServer("", {FUZUKUE_SYNC_SERVER:process.execPath}, home), process.execPath);
    await assert.rejects(findServer("paper-server", {}, home), /絶対パス/);
    await assert.rejects(findServer(join(home, "unknown"), {}, home), /絶対パス/);
});

test("jump uses the saved pairing and preserves both editor buffers", {skip:!process.env.FUZUKUE_SYNC_SERVER}, async t => {
    const root=await mkdtemp(join(tmpdir(),"jumper 原稿 "));
    t.after(()=>rm(root,{recursive:true,force:true}));
    const tex=join(root,"main.tex"), yu=join(root,"main.yu"), part=join(root,"proof.tex");
    await writeFile(tex,"\\documentclass{amsart}\n\\begin{document}\n\\input{proof}\n\\end{document}\n");
    await writeFile(part,"数式のあと Here is a proof.\r\n");
    const server=process.env.FUZUKUE_SYNC_SERVER;
    const result=await invoke(server,{action:"sync",root,path:"main.tex"});
    assert.equal(result.status,"applied");
    const docs=await Promise.all([yu,part].map(async file=>{
        const text=await readFile(file,"utf8");
        return {uri:uri(file),isDirty:false,version:1,getText:()=>text};
    }));
    const point=doc=>{
        const lines=doc.getText().split("\n"), line=lines.findIndex(l=>l.includes("proof."));
        return {line,character:lines[line].indexOf("proof.")+1,isEqual(p){return p===this;}};
    };
    const editors=docs.map((document,i)=>({document,viewColumn:i+1,selection:{
        start:point(document),active:{line:0,character:0},isEqual(s){return s===this;},
    }}));
    const shown=[];
    const api={
        window:{activeTextEditor:editors[0],visibleTextEditors:editors,
            showTextDocument:(d,args)=>shown.push([d,args])},
        workspace:{isTrusted:true,getConfiguration:()=>({get:()=>server}),
            getWorkspaceFolder:()=>({uri:uri(root)}),textDocuments:docs,
            openTextDocument:file=>docs.find(d=>d.uri.fsPath===file)},
        Range:class{constructor(line,ch){this.line=line;this.ch=ch;}},
    };
    for(const i of [0,1]){
        api.window.activeTextEditor=editors[i];
        await jumpToPair(api);
        const [doc,{viewColumn,selection}]=shown.pop(), other=editors[1-i];
        assert.equal(doc,other.document);
        assert.equal(viewColumn,other.viewColumn);
        assert.equal(selection.line,other.selection.start.line);
        assert.equal(selection.ch,other.selection.start.character);
    }
    docs[0].isDirty=true;
    await assert.rejects(jumpToPair(api), /保存/);
    docs[0].isDirty=false;
    const waiting=jumpToPair(api);
    api.window.activeTextEditor=editors[0];
    await waiting;
    assert.equal(shown.length,0);
    for (const doc of docs) assert.equal(await readFile(doc.uri.fsPath,"utf8"),doc.getText());
});

test("installed backend imports and applies only the checked revision", {skip:!process.env.FUZUKUE_SYNC_SERVER}, async t => {
    const root = await mkdtemp(join(tmpdir(), "yumark 原稿 "));
    t.after(() => rm(root, {recursive:true, force:true}));
    const file = join(root, "paper one.tex");
    await writeFile(file, "\\documentclass{amsart}\n\\begin{document}\nA claim.\n\\end{document}\n");
    const call = r => invoke(process.env.FUZUKUE_SYNC_SERVER,r);
    assert.equal((await synchronize({root,file,guard,call})).status, "applied");
    const draft = join(root,"paper one.yu");
    const original = await readFile(draft,"utf8");
    assert.match(original, /A claim/);
    await writeFile(draft,original.replace("A claim","A proposition"));
    await assert.rejects(synchronize({root,file:draft,guard,call,inspect:async () => {
        await writeFile(file, (await readFile(file,"utf8")).replace("A claim","A theorem"));
        return true;
    }}), /変わり|変更/);
    assert.match(await readFile(file,"utf8"), /A theorem/);
});
