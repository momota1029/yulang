import * as vscode from "vscode";
import { basename, dirname } from "node:path";
import { randomBytes } from "node:crypto";
import { delta, normalize, position, startEngine } from "./engine.mjs";
import { frameMap, literal, panelEdits } from "./paper.mjs";
import { panelHtml } from "./html.mjs";

const {window, workspace, Uri} = vscode;
const supported = name => /\.(yu|bib|toml|txt|csv)$/.test(name);
const english = !vscode.env.language.startsWith("ja");
const t = (ja,en) => english ? en : ja;

export function openPreview(dir, root, column, onClose) {
    const folder = Uri.file(dirname(root.fsPath)), name = basename(root.fsPath);
    const panel = window.createWebviewPanel("yumark.preview", "Yumark · " + name,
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
    const path = file => Uri.joinPath(folder,file);
    const inBook = uri => uri.scheme === "file" && dirname(uri.fsPath) === folder.fsPath && supported(basename(uri.fsPath));

    // Scan once. An edit to an open chapter needs no directory listing
    // or file reads. Never discard pending names if a newer edit arrives
    // while VS Code is loading an older revision.
    const dirty = new Set();
    let initialized = false;
    async function snapshot() {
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

    function change(uri) {
        if (!inBook(uri) || closed) return;
        dirty.add(basename(uri.fsPath));
        revision++;
        diagnostics.clear();
        post({kind:"editing"});
        clearTimeout(timer);
        timer = setTimeout(build,45);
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
            sent = files;
            const reply = await engine.request({op:"build",revision:id,changes,english});
            if (closed || id !== revision) return;
            if (reply.error) {
                if (!Array.isArray(reply.error)) return fail(reply.error);
                const [message,file,start,end,line] = reply.error;
                if (files.has(file)) {
                    const uri = path(file), span = range(files.get(file),start,end);
                    if (!reported(uri,span)) {
                        const issue = new vscode.Diagnostic(span,message,vscode.DiagnosticSeverity.Error);
                        issue.source = "Yumark";
                        diagnostics.set(uri,[issue]);
                    }
                }
                return fail(file+" ("+line+") · "+message);
            }
            inputs = files;
            rendered = id;
            info = JSON.parse(reply.info);
            frameId = undefined;
            post({kind:"book",revision:id,info});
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
        const doc = await workspace.openTextDocument(path(file));
        if (closed || revision !== id || normalize(doc.getText()) !== inputs.get(file)) return;
        const target = range(inputs.get(file),start,end);
        const editor = await window.showTextDocument(doc, {viewColumn:column, preview:false});
        if (closed || revision !== id) return;
        editor.selection = new vscode.Selection(target.start,target.end);
        editor.revealRange(target,vscode.TextEditorRevealType.InCenterIfOutsideViewport);
    }

    async function reveal(editor) {
        if (!editor || !inBook(editor.document.uri) || revision !== rendered) return;
        const doc = editor.document, file = basename(doc.uri.fsPath);
        if (!inputs.has(file) || !file.endsWith(".yu")) return;
        const id = ++cursorId, version = revision;
        const prefix = doc.getText(new vscode.Range(new vscode.Position(0,0),editor.selection.active));
        try {
            const result = await engine.request({op:"locate",revision:version,file,offset:Buffer.byteLength(normalize(prefix))});
            if (id === cursorId && version === revision && result.hit) {
                post({kind:"cursor",revision:version,placement:result.hit.placement});
            }
        } catch (error) { if (!closed && version === revision) fail(error.message); }
    }

    async function exportPdf() {
        const id = revision;
        if (id !== rendered) return window.showWarningMessage(t("最新の組版を待ってください。","Wait for a successful preview."));
        const uri = await window.showSaveDialog({
            defaultUri:path(name.slice(0,-3)+".pdf"), filters:{PDF:["pdf"]}
        });
        if (!uri || closed) return;
        const stale = t("原稿が変わりました。もう一度書き出してください。","The manuscript changed. Export again.");
        try {
            if (revision !== id) throw Error(stale);
            if (!/\.pdf$/i.test(uri.path)) throw Error(t("拡張子を .pdf にしてください。","Choose a .pdf file."));
            const data = await engine.request({op:"pdf",revision:id});
            if (closed || revision !== id) throw Error(stale);
            if (!Buffer.isBuffer(data)) throw Error(String(data.error));
            await workspace.fs.writeFile(uri,data);
            window.setStatusBarMessage("Yumark · "+uri.fsPath,4000);
        } catch (error) { window.showErrorMessage(error.message); }
    }

    async function edit(msg) {
        const id = msg.revision;
        if (!info || closed || applying || rendered !== id || revision !== id || !Number.isSafeInteger(msg.token)) return false;
        if (msg.kind === "begin") {
            if (!map || frameId !== msg.frameId || frameId === undefined) return false;
            const run = literal(map, inputs, msg.index, msg.right);
            if (!run) return false;
            draft = {...run,id,token:msg.token};
            post({kind:"draft",revision:id,token:msg.token,text:run.text,caret:run.caret,box:run.box});
            return true;
        }
        let edits, file = name;
        if (msg.kind === "replace") {
            if (!draft || draft.id !== id || draft.token !== msg.token || typeof msg.text !== "string" ||
                Buffer.byteLength(msg.text) > 1024*1024) return false;
            file = draft.file;
            edits = [{start:draft.start,end:draft.end,text:msg.text}];
        } else {
            edits = panelEdits(info,inputs.get(name),msg.index,msg.x,msg.y);
        }
        if (!edits?.length) return false;
        applying = true;
        try {
            const doc = await workspace.openTextDocument(path(file));
            if (closed || revision !== id || doc.isClosed || normalize(doc.getText()) !== inputs.get(file)) return false;
            const change = new vscode.WorkspaceEdit();
            for (const {start,end,text} of edits) change.replace(doc.uri, range(inputs.get(file),start,end), text);
            const ok = await workspace.applyEdit(change);
            if (ok) draft = undefined;
            return ok;
        } finally { applying = false; }
    }

    async function receive(msg) {
        if (msg.kind === "ready") {
            ready = true;
            change(root);
        } else if (["begin","replace","place"].includes(msg.kind)) {
            let ok = false;
            try { ok = await edit(msg); }
            finally {
                if (!ok || msg.kind !== "begin") post({kind:"edited",token:msg.token,ok});
            }
        } else if (msg.kind === "jump") {
            await jump(msg);
        } else if (msg.kind === "export") {
            await exportPdf();
        } else if (msg.kind === "view" && msg.revision === rendered) {
            const {revision,first,end,base,reset,serial} = msg;
            const result = await engine.request({op:"view",revision,first,end,base,reset});
            if (!result.error) {
                map = frameMap(map,result);
                frameId = serial;
                post({kind:"frame",revision,serial,...result});
            }
        }
    }
    const watcher = workspace.createFileSystemWatcher(new vscode.RelativePattern(folder,"*"));
    disposables.push(engine,watcher,watcher.onDidChange(change),watcher.onDidCreate(change),watcher.onDidDelete(change),
        workspace.onDidChangeTextDocument(e => { if (e.contentChanges.length) change(e.document.uri); }),
        workspace.onDidCloseTextDocument(doc => change(doc.uri)),
        panel.onDidChangeViewState(() => { if (panel.visible) post({kind:"refresh"}); }),
        web.onDidReceiveMessage(msg => receive(msg).catch(e => fail(e.message))));
    panel.onDidDispose(() => {
        closed = true;
        clearTimeout(timer);
        for (const d of disposables) d.dispose();
        onClose();
    });
    web.html = panelHtml(web,dir,randomBytes(16).toString("hex"),t);
    return { dispose: () => panel.dispose(), reveal, exportPdf };
}
