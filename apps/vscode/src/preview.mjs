import * as vscode from "vscode";
import { basename, dirname } from "node:path";
import { randomBytes } from "node:crypto";
import { delta, normalize, position, startEngine } from "./engine.mjs";
import { frameMap, pageSession, pageRanges, replaceOnPage, panelEdits } from "./paper.mjs";
import { figureName, measureFigures, pdfBytes, previewBytes } from "./figures.mjs";
import { panelHtml } from "./html.mjs";
import { texSession } from "./tex-preview.mjs";

const {window, workspace, Uri} = vscode;
const supported = name => /\.(yu|bib|toml|txt|csv)$/.test(name);
const english = !vscode.env.language.startsWith("ja");
const t = (ja,en) => english ? en : ja;

export function openPreview(dir, root, column, onClose) {
    const folder = Uri.file(dirname(root.fsPath)), title = basename(root.fsPath);
    const name = title.replace(/\.tex$/i, ".yu");
    const tex = /\.tex$/i.test(title) ? texSession(workspace,root,name) : undefined;
    let projection, follow = tex ? {editor:window.activeTextEditor,automatic:true} : undefined;
    const media = () => tex ? projection.images : folder.fsPath;
    const panel = window.createWebviewPanel("yumark.preview", "Yumark · " + title,
        {viewColumn:vscode.ViewColumn.Beside, preserveFocus:true},
        {enableScripts:true,retainContextWhenHidden:true,localResourceRoots:[Uri.file(dir)]});
    const web = panel.webview;
    const diagnostics = vscode.languages.createDiagnosticCollection("Yumark");
    const disposables = [diagnostics];
    let revision = 0, rendered = -1, ready = false, closed = false;
    let info, map, frameId, draft, applying = false;
    let timer, building = false, cursorId = 0;
    let sent = new Map(), inputs = new Map();
    const post = msg => { if (!closed) void web.postMessage(msg); };
    const fail = message => post({kind:"error",message});
    const engine = startEngine(dir,name,fail);
    // Only names supplied by the native frame are eligible for preview.
    const figures = new Set();
    const sizes = new Map();
    const exports = new Set();
    let decoding, measuring;
    async function previewFigures({names,revision:id,serial}) {
        if (closed || id !== revision || id !== rendered || serial !== frameId || !Array.isArray(names)) return;
        decoding?.abort();
        decoding = new AbortController();
        const {signal} = decoding;
        for (const name of new Set(names)) {
            if (signal.aborted || id !== revision || serial !== frameId) return;
            if (!figures.has(name)) continue;
            try {
                const data = await previewBytes(dir,media(),name,signal,t);
                if (!signal.aborted && id === revision && serial === frameId)
                    post({kind:"figure",serial,name,data:data.toString("base64")});
            } catch (error) {
                if (!signal.aborted && id === revision && serial === frameId)
                    post({kind:"figure",serial,name,error:error.message});
            }
        }
    }
    const path = file => Uri.joinPath(folder,file);
    const inBook = uri => tex ? tex.watches(uri) :
        uri.scheme === "file" && dirname(uri.fsPath) === folder.fsPath && supported(basename(uri.fsPath));

    // Scan once. An edit to an open chapter needs no directory listing
    // or file reads. Never discard pending names if a newer edit arrives
    // while VS Code is loading an older revision.
    const dirty = new Set();
    let initialized = false;
    async function snapshot() {
        if (tex) {
            const next = await tex.project();
            if (closed) return new Map();
            if (projection) {
                for (const [key,bytes] of projection.images) {
                    if (!next.images.get(key)?.equals(bytes)) {
                        sizes.delete(key);
                        post({kind:"figureChanged",name:key});
                    }
                }
            }
            projection = next;
            measuring = new AbortController();
            try {
                await measureFigures(dir,media(),next.files,sizes,measuring.signal,t);
            } finally { measuring = undefined; }
            return next.files;
        }
        const files = new Map(sent);
        const open = new Map(workspace.textDocuments.filter(d => inBook(d.uri))
            .map(d => [basename(d.uri.fsPath), d]));
        const names = new Set(dirty);
        if (!initialized) {
            for (const [file,type] of await workspace.fs.readDirectory(folder)) {
                if (type === vscode.FileType.File && supported(file)) names.add(file);
            }
            for (const [file,doc] of open) if (doc.isDirty) names.add(file);
        }
        await Promise.all([...names].map(async file => {
            const doc = open.get(file);
            if (doc) {
                files.set(file,normalize(doc.getText()));
                return;
            }
            const uri = path(file);
            try {
                if ((await workspace.fs.stat(uri)).type !== vscode.FileType.File) {
                    files.delete(file);
                    return;
                }
                files.set(file,normalize(new TextDecoder().decode(await workspace.fs.readFile(uri))));
            } catch (error) {
                if (error.code !== "FileNotFound") throw error;
                files.delete(file);
            }
        }));
        measuring = new AbortController();
        try {
            await measureFigures(dir,folder.fsPath,files,sizes,measuring.signal,t);
        } finally { measuring = undefined; }
        return files;
    }

    // Layout and execution can produce errors beyond the LSP's checks.
    // When both report the same span, keep one underline and one problem.
    function reported(uri,range) {
        return vscode.languages.getDiagnostics(uri).some(d => d.source === "yulang" && d.range.isEqual(range));
    }
    disposables.push(vscode.languages.onDidChangeDiagnostics(({uris}) => {
        for (const uri of uris) {
            const issue = diagnostics.get(uri)?.[0];
            if (issue && reported(uri,issue.range)) diagnostics.delete(uri);
        }
    }));

    let expected;
    function change(uri, fromPaper = false) {
        if (closed) return;
        const file = basename(uri.fsPath);
        if (tex) {
            if (!inBook(uri)) return;
            decoding?.abort();
        } else if (uri.scheme === "file" && dirname(uri.fsPath) === folder.fsPath && figureName(file)) {
            for (const job of exports) if (job.inputs.has(file)) job.stale = true;
            const remeasure = sizes.delete(file);
            if (!remeasure && !figures.has(file)) return;
            decoding?.abort();
            post({kind:"figureChanged",name:file});
            if (!remeasure) return;
        } else {
            if (!inBook(uri)) return;
            dirty.add(file);
        }
        measuring?.abort();
        revision++;
        diagnostics.clear();
        if (!fromPaper) draft = undefined;
        post({kind:"editing",fromPaper});
        clearTimeout(timer);
        timer = setTimeout(build,tex ? 240 : 45);
    }

    // While a command is open, only reflow the spelling captured by the
    // last successful native build. Keep its sources as the next delta base.
    let opened;
    async function reflow(files, changes, id) {
        const r = draft?.reveal;
        if (!opened || !r || r.file !== name || r.start !== opened.start ||
            Object.keys(changes).length !== 1 || !changes[name] || draft.value !== files.get(name)) return false;
        const before = Buffer.from(inputs.get(name)), after = Buffer.from(draft.value);
        if (!before.subarray(0,r.start).equals(after.subarray(0,r.start)) ||
            !before.subarray(opened.end).equals(after.subarray(r.end))) return false;
        const entry = map?.entries.find(e => e.kind === "spelling" && (e.file || map.file) === name &&
            e.source.start >= opened.start && e.source.end <= opened.end);
        if (!entry) return false;
        const page = entry.placement.page;
        const result = await engine.request({op:"draft",revision:rendered,page,text:after.subarray(r.start,r.end).toString()});
        if (closed || revision !== id) return true;
        if (result.error) return false;
        post({kind:"spelling",revision:id,token:draft.token,view:result.view,paths:result.paths});
        return true;
    }

    async function build() {
        if (!ready || building || closed) return;
        building = true;
        const id = revision;
        try {
            const files = await snapshot();
            if (closed || id !== revision) return;
            initialized = true;
            dirty.clear();
            const changes = delta(sent,files);
            if (await reflow(files,changes,id)) {
                dirty.add(name);
                return;
            }
            if (closed || revision !== id) {
                for (const file of Object.keys(changes)) dirty.add(file);
                return;
            }
            sent = files;
            opened = undefined;
            const reply = await engine.request({op:"build",revision:id,changes,english,reveal:draft?.reveal});
            if (closed || id !== revision) return;
            if (reply.error) {
                if (!Array.isArray(reply.error)) return fail(reply.error);
                const [message,file,start,end,line] = reply.error;
                if (!tex && files.has(file)) {
                    const uri = path(file), span = range(files.get(file),start,end);
                    if (!reported(uri,span)) {
                        const issue = new vscode.Diagnostic(span,message,vscode.DiagnosticSeverity.Error);
                        issue.source = "Yumark";
                        diagnostics.set(uri,[issue]);
                    }
                }
                return post({kind:"error",revision:id,message:file+" ("+line+") · "+message});
            }
            inputs = files;
            if (draft?.reveal?.file === name) opened = draft.reveal;
            rendered = id;
            info = JSON.parse(reply.info);
            frameId = undefined;
            post({kind:"book",revision:id,info,pending:projection?.pending,raw:projection?.raw,
                literalCommands:projection?.literalCommands});
            if (follow) {
                const {editor,automatic} = follow;
                follow = undefined;
                if (window.activeTextEditor === editor) void reveal(editor,automatic);
            }
        } catch (error) {
            if (id === revision) fail(error.message);
        } finally {
            building = false;
            if (id !== revision && !closed) {
                clearTimeout(timer);
                timer = setTimeout(build,0);
            }
        }
    }

    function range(text,start,end) {
        return new vscode.Range(new vscode.Position(...position(text,start)),new vscode.Position(...position(text,end)));
    }
    async function jump({file,start,end,revision:id}) {
        if (id !== rendered || id !== revision || !inputs.has(file)) return;
        const origin = tex && file === name ? projection.inverse(start,end) : undefined;
        if (tex && !origin) return;
        const doc = await workspace.openTextDocument(origin ? Uri.file(tex.fullPath(origin.path)) : path(file));
        if (closed || revision !== id || normalize(doc.getText()) !== (origin?.text ?? inputs.get(file))) return;
        const target = origin ? new vscode.Range(new vscode.Position(...origin.start),new vscode.Position(...origin.end))
            : range(inputs.get(file),start,end);
        const editor = await window.showTextDocument(doc, {viewColumn:column, preview:false});
        if (closed || revision !== id) return;
        editor.selection = new vscode.Selection(target.start,target.end);
        editor.revealRange(target,vscode.TextEditorRevealType.InCenterIfOutsideViewport);
    }

    async function reveal(editor,automatic = false) {
        if (!editor || !inBook(editor.document.uri)) return;
        if (revision !== rendered) { follow = {editor,automatic}; return; }
        const doc = editor.document, file = tex ? name : basename(doc.uri.fsPath);
        if (!inputs.has(file) || !file.endsWith(".yu")) return;
        const id = ++cursorId, version = revision;
        let offset;
        if (tex) {
            const key = tex.pathFor(doc.uri);
            if (!projection.originals.has(key) || normalize(projection.originals.get(key)) !== normalize(doc.getText())) return;
            offset = projection.forward(key,editor.selection.active);
            if (offset === undefined) return;
        } else {
            const prefix = doc.getText(new vscode.Range(new vscode.Position(0,0),editor.selection.active));
            offset = Buffer.byteLength(normalize(prefix));
        }
        try {
            const result = await engine.request({op:"locate",revision:version,file,offset});
            if (id === cursorId && version === revision && result.hit) {
                post({kind:"cursor",revision:version,placement:result.hit.placement,automatic});
            }
        } catch (error) { if (!closed && version === revision) fail(error.message); }
    }

    async function exportPdf() {
        const id = revision;
        if (id !== rendered) return window.showWarningMessage(t("最新の組版を待ってください。","Wait for a successful preview."));
        const uri = await window.showSaveDialog({
            defaultUri:path(name.slice(0,-3)+(tex ? ".yumark.pdf" : ".pdf")), filters:{PDF:["pdf"]}
        });
        if (!uri || closed) return;
        const stale = t("原稿が変わりました。もう一度書き出してください。","The manuscript changed. Export again.");
        const job = {inputs:new Set(),stale:false};
        exports.add(job);
        try {
            if (revision !== id) throw Error(stale);
            if (!/\.pdf$/i.test(uri.path)) throw Error(t("拡張子を .pdf にしてください。","Choose a .pdf file."));
            if (tex && [...projection.inputs].some(file => tex.fullPath(file).toLowerCase() === uri.fsPath.toLowerCase())) {
                throw Error(t("入力ファイルとは別の保存先を選んでください。","Choose a different file from the inputs."));
            }
            const data = await pdfBytes(engine,id,media(),file => {
                if (closed || revision !== id || job.stale) throw Error(stale);
                if (!file) return;
                job.inputs.add(file);
                if (path(file).fsPath.toLowerCase() === uri.fsPath.toLowerCase())
                    throw Error(t("図とは別の保存先を選んでください。","Choose a different name from the input figure."));
            },t);
            await workspace.fs.writeFile(uri,data);
            window.setStatusBarMessage("Yumark · "+uri.fsPath,4000);
        } catch (error) { window.showErrorMessage(error.message); }
        finally { exports.delete(job); }
    }

    async function edit(msg) {
        const id = msg.revision;
        if (!info || closed || applying || revision !== id || !Number.isSafeInteger(msg.token)) return false;
        if (msg.kind === "begin") {
            if (rendered !== id || !map || frameId !== msg.frameId || frameId === undefined) return false;
            const session = pageSession(map,inputs,msg.index,msg.token);
            if (!session) return false;
            draft = session;
            post({kind:"draft",revision:id,token:msg.token,file:draft.file,text:draft.value});
            return true;
        }
        const typing = msg.kind === "sync";
        if (typing && draft?.token !== msg.token) return false;
        const file = typing ? draft.file : name;
        const source = typing ? draft.value : inputs.get(name);
        let next, edits;
        if (typing) {
            next = msg.edit ? replaceOnPage(draft,msg.edit) : {...draft};
            if (!next) return false;
            next.reveal = undefined;
            if (msg.reveal) {
                const {start,end} = msg.reveal;
                if (Number.isSafeInteger(start) && Number.isSafeInteger(end) && start < end &&
                    next.ranges.some(r => r.start <= start && end <= r.end)) next.reveal = {file,start,end};
            }
            edits = msg.edit ? [msg.edit] : [];
        } else {
            if (rendered !== id) return false;
            edits = panelEdits(info,source,msg.index,msg.x,msg.y);
            if (!edits?.length) return false;
        }
        applying = true;
        try {
            const doc = await workspace.openTextDocument(path(file));
            if (closed || revision !== id || doc.isClosed || normalize(doc.getText()) !== source) return false;
            if (edits.length) {
                const changeSet = new vscode.WorkspaceEdit();
                for (const {start,end,text} of edits) changeSet.replace(doc.uri, range(source,start,end), text);
                if (typing) expected = next;
                if (!await workspace.applyEdit(changeSet)) return false;
            }
            if (typing) {
                if (revision !== id || normalize(doc.getText()) !== next.value) return false;
                draft = next;
                change(doc.uri,true);
                if (msg.save) void doc.save();
            }
            return true;
        } finally { applying = false; expected = undefined; }
    }

    async function receive(msg) {
        if (msg.kind === "ready") {
            ready = true;
            change(root);
        } else if (["begin","sync","place"].includes(msg.kind)) {
            let ok = false;
            try { ok = !tex && await edit(msg); }
            finally {
                if (!ok || msg.kind !== "begin") post({kind:"edited",token:msg.token,seq:msg.seq,ok,revision});
            }
        } else if (msg.kind === "jump") {
            await jump(msg);
        } else if (msg.kind === "export") {
            await exportPdf();
        } else if (msg.kind === "figures") {
            await previewFigures(msg);
        } else if (msg.kind === "view" && msg.revision === rendered) {
            const {revision,first,end,base,reset,serial} = msg;
            const result = await engine.request({op:"view",revision,first,end,base,reset});
            if (!result.error) {
                const view = JSON.parse(result.view);
                if (!result.patch) figures.clear();
                for (const page of view.pages) {
                    for (const item of result.patch ? page.items : page) {
                        if (item[0] === -4 && figureName(item[5])) figures.add(item[5]);
                    }
                }
                map = frameMap(map,result,view);
                frameId = serial;
                if (draft && revision === rendered && inputs.get(draft.file) === draft.value) {
                    draft.ranges = pageRanges(map,draft.file);
                }
                post({kind:"frame",revision,serial,...result});
            }
        }
    }
    const watcher = workspace.createFileSystemWatcher(tex ?
        new vscode.RelativePattern(Uri.file(tex.folder),"**/*.{tex,TeX,TEX,inc,bib,sty,cls,def,png,pdf,jpg,jpeg}") :
        new vscode.RelativePattern(folder,"*"));
    // A save may also fire a delayed filesystem event. Rebuilding the same
    // revision clears the cursor hint. Compare actual contents, since a pull
    // or another editor may have replaced the file in the meantime.
    async function diskChange(uri) {
        const prior = tex ? projection?.originals.get(tex.pathFor(uri)) :
            inBook(uri) ? inputs.get(basename(uri.fsPath)) : undefined;
        if (typeof prior === "string" && revision === rendered) {
            const when = revision;
            try {
                if ((await workspace.fs.stat(uri)).size <= 4*1024*1024) {
                    const text = new TextDecoder().decode(await workspace.fs.readFile(uri));
                    if (when === revision && normalize(text) === normalize(prior)) return;
                }
            } catch { /* Re-read the whole dependency graph if it disappeared. */ }
        }
        change(uri);
    }
    disposables.push(engine,watcher,watcher.onDidChange(diskChange),watcher.onDidCreate(diskChange),watcher.onDidDelete(change),
        workspace.onDidChangeTextDocument(e => {
            if (!e.contentChanges.length) return;
            if (expected && path(expected.file).toString() === e.document.uri.toString() &&
                normalize(e.document.getText()) === expected.value) return;
            change(e.document.uri);
        }),
        workspace.onDidSaveTextDocument(doc => {
            const editor = window.activeTextEditor;
            if (editor?.document !== doc || !inBook(doc.uri) ||
                !workspace.getConfiguration("yumark.preview",doc.uri).get("followOnSave",true)) return;
            void reveal(editor,true);
        }),
        workspace.onDidCloseTextDocument(doc => change(doc.uri)),
        panel.onDidChangeViewState(() => { if (panel.visible) post({kind:"refresh"}); }),
        web.onDidReceiveMessage(msg => receive(msg).catch(e => fail(e.message))));
    panel.onDidDispose(() => {
        closed = true;
        decoding?.abort();
        measuring?.abort();
        clearTimeout(timer);
        for (const d of disposables) d.dispose();
        onClose();
    });
    web.html = panelHtml(web,dir,randomBytes(16).toString("hex"),t,!!tex);
    return { dispose: () => panel.dispose(), reveal, exportPdf };
}
