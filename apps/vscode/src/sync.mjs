// One explicit entry, one verified plan and one guarded write. The
// helper owns conversion and merging, including for split manuscripts.
import { execFile } from "node:child_process";
import { access, lstat, readFile, realpath } from "node:fs/promises";
import { createHash } from "node:crypto";
import { homedir } from "node:os";
import { basename, dirname, isAbsolute, join, normalize, relative, sep } from "node:path";

const supported = uri => uri?.scheme === "file" && /\.(?:tex|yu)$/i.test(uri.fsPath);
const key = path => process.platform === "win32" ? normalize(path).toLowerCase() : normalize(path);
const exists = file => access(file).then(() => true, () => false);

export async function findServer(setting, env = process.env, home = homedir()) {
    const explicit = setting || env.FUZUKUE_SYNC_SERVER;
    if (explicit) {
        if (!isAbsolute(explicit) || !(await exists(explicit))) {
            throw Error("yumark.sync.serverPath に fuzukue-v3-server の絶対パスを指定してください。");
        }
        return explicit;
    }
    const name = "fuzukue-v3-server" + (process.platform === "win32" ? ".exe" : "");
    const candidates = [
        join(home, "Applications", "Fuzukue v3.app", "Contents", "MacOS", name),
        join(home, ".local", "bin", name),
    ];
    if (env.LOCALAPPDATA) {
        candidates.unshift(join(env.LOCALAPPDATA, "Programs", "Fuzukue-v3", "data", "target", "release", name));
    }
    const launcher = await realpath(join(home, ".local", "bin", "fuzukue")).catch(() => "");
    if (launcher.endsWith(join("scripts", "start-v3-linux.sh"))) {
        candidates.push(join(dirname(dirname(launcher)), "linux", name));
    }
    for (const path of candidates) if (isAbsolute(path) && await exists(path)) return path;
    throw Error("Fuzukue v3 が見つかりません。インストール先を変更した場合は yumark.sync.serverPath を設定してください。");
}

export function invoke(server, request) {
    return new Promise((resolve, reject) => {
        const child = execFile(server, ["--tex-sync", "--json"], {
            windowsHide: true, maxBuffer: 96 * 1024 * 1024, encoding: "utf8",
        }, (error, stdout) => {
            if (error) {
                reject(Error("同期機能を起動できません。Fuzukue v3 を更新してください。 " + (error.code || "")));
                return;
            }
            try {
                const result = JSON.parse(stdout);
                if (result.error) throw Error(result.error);
                if (!["ready", "clean", "applied", "conflict", "tracked", "unpaired","preview","positions"].includes(result.status)) {
                    throw Error("同期結果を読み取れません。");
                }
                resolve(result);
            } catch (error) { reject(error); }
        });
        child.stdin?.on("error", error => { if (error.code !== "EPIPE") reject(error); });
        child.stdin?.end(JSON.stringify(request));
    });
}

export function unsaved(documents, plan, root) {
    const used = new Set([...plan.inputs, ...plan.files.map(f => f.path)].map(p => key(join(root, p))));
    return documents.find(doc => doc.isDirty && doc.uri.scheme === "file" && used.has(key(doc.uri.fsPath)));
}

export async function synchronize({ root, file, call, choose, inspect, guard, pairedOnly, follow }) {
    const path = relative(root, file).split(sep).join("/");
    if (isAbsolute(path) || path === ".." || path.startsWith("../")) throw Error("作業フォルダ外の原稿です。");
    const request = { root, path, choices: [] };
    if (pairedOnly) request.paired_only = true;
    if (follow) request.follow = follow;
    let plan = await call(request);
    guard(plan);
    while (plan.status === "conflict") {
        if (!choose) return plan;
        for (const conflict of plan.conflicts) {
            const side = await choose(conflict);
            if (side !== "tex" && side !== "yumark") return;
            request.choices.push(side);
        }
        request.ticket = plan.ticket;
        plan = await call(request);
        guard(plan);
    }
    if (plan.status === "clean") return plan;
    if (plan.status !== "ready" || !plan.ticket || !plan.plan) throw Error("同期する内容を確定できません。");
    if (inspect && !await inspect(plan)) return;
    guard(plan);
    return call({ ...request, action: "apply", ticket: plan.ticket, plan: plan.plan });
}

function diffs(vscode, context) {
    const scheme = "yumark-sync";
    const content = new Map();
    context.subscriptions.push(
        vscode.workspace.registerTextDocumentContentProvider(scheme, {
            provideTextDocumentContent: uri => content.get(uri.toString()) ?? "",
        }),
        vscode.workspace.onDidCloseTextDocument(doc => content.delete(doc.uri.toString())),
    );
    let serial = 0;
    function virtual(file, source) {
        const uri = vscode.Uri.from({ scheme, path: "/" + file, query: String(++serial) });
        content.set(uri.toString(), source);
        return uri;
    }
    return async plan => {
        const documents = plan.files.filter(file => typeof file.after === "string");
        for (const {path, before, after} of documents) {
            await vscode.commands.executeCommand("vscode.diff", virtual(path,before), virtual(path,after),
                basename(path) + "  保存済み ↔ 同期後", {preview: false});
        }
        const label = "この差分を同期";
        const message = documents.length ? "表示した差分と対応表を同期しますか？" : "対応表または補助ファイルを更新しますか？";
        return (await vscode.window.showInformationMessage(message, label)) === label;
    };
}

// There may be several open editors for one manuscript. Track only
// dependencies returned by the importer and reuse one directory watcher
// across them. A save/rename sequence (e.g. git pull) should settle before
// asking the helper to read the new revision.
export function subscriptions(vscode, context, check) {
    const { workspace, window } = vscode;
    const timers = new Map(), documents = new Map(), directories = new Map(), tracking = new Map();
    let disposed = false;
    const opened = uri => workspace.textDocuments.some(d => d.uri.toString() === uri.toString());
    function schedule(uri) {
        if (!supported(uri) || disposed) return;
        const id = key(uri.fsPath);
        clearTimeout(timers.get(id));
        timers.set(id, setTimeout(() => {
            timers.delete(id);
            if (!disposed && opened(uri)) void check(uri, "follow");
        }, 650));
    }
    function close(uri) {
        if (!supported(uri)) return;
        const id = key(uri.fsPath);
        clearTimeout(timers.get(id));
        timers.delete(id);
        documents.delete(id);
        tracking.delete(id);
        prune();
    }
    function prune() {
        for (const [dir, watcher] of directories) {
            if (![...documents.values()].some(doc => doc.folders.has(dir))) {
                watcher.dispose();
                directories.delete(dir);
            }
        }
    }
    function changed(uri) {
        const name = key(uri.fsPath);
        for (const doc of documents.values()) {
            if (doc.files.has(name)) schedule(doc.uri);
        }
    }
    async function track(uri, root, inputs) {
        if (disposed || !opened(uri)) return;
        // Fold case for matching Windows notifications only. RelativePattern
        // needs the spelling of the actual directory, including its drive.
        const files = new Set(), folders = new Map();
        // A missing figure may arrive with its entire directory. Watch
        // the first missing component, then descend on the next status.
        // Share one asynchronous lookup per directory in this pass.
        const existing = new Map();
        const document = key(uri.fsPath);
        tracking.set(document, existing);
        await Promise.all(inputs.map(async input => {
            const rel = relative(root, join(root, input));
            if (!rel || isAbsolute(rel) || rel === ".." || rel.startsWith(".." + sep)) return;
            // Descend from the workspace. A nested path can be a real
            // directory even when one of its ancestors is a symlink.
            let dir = root, file;
            const parts = rel.split(sep);
            for (const [i, part] of parts.entries()) {
                file = join(dir, part);
                if (i === parts.length - 1) break;
                if (!existing.has(file)) {
                    existing.set(file, lstat(file).then(info => info.isDirectory(), () => false));
                }
                if (!await existing.get(file)) break;
                dir = file;
            }
            files.add(key(file));
            if (!folders.has(key(dir))) folders.set(key(dir), dir);
        }));
        if (tracking.get(document) !== existing) return;
        tracking.delete(document);
        if (disposed || !opened(uri)) return;
        const previous = documents.get(document);
        documents.set(document, { uri, folders, files });
        for (const [id, dir] of folders) {
            if (directories.has(id)) continue;
            const watcher = workspace.createFileSystemWatcher(new vscode.RelativePattern(dir, "*"));
            watcher.onDidChange(changed);
            watcher.onDidCreate(changed);
            watcher.onDidDelete(changed);
            directories.set(id, watcher);
        }
        prune();
        // A checkout can land between reading the map and installing
        // file watches. Re-check once after subscribing to a new input.
        if (!previous || [...files].some(path => !previous.files.has(path))) schedule(uri);
    }
    function reset() {
        for (const timer of timers.values()) clearTimeout(timer);
        for (const watcher of directories.values()) watcher.dispose();
        timers.clear();
        tracking.clear();
        directories.clear();
        documents.clear();
    }
    const refresh = () => workspace.textDocuments.forEach(doc => schedule(doc.uri));
    context.subscriptions.push(
        { dispose() { disposed = true; reset(); } },
        workspace.onDidOpenTextDocument(doc => schedule(doc.uri)),
        window.onDidChangeActiveTextEditor(editor => schedule(editor?.document.uri)),
        workspace.onDidCloseTextDocument(doc => close(doc.uri)),
        window.onDidChangeWindowState(state => { if (state.focused) refresh(); }),
        workspace.onDidChangeConfiguration(e => {
            if (e.affectsConfiguration("yumark.sync")) { reset(); refresh(); }
        }),
    );
    refresh();
    return { track, schedule, close, opened };
}

const outside = path => isAbsolute(path) || path === ".." || path.startsWith(".."+sep);
const digest = bytes => createHash("sha256").update(bytes).digest("hex");
const normal = text => text.replace(/^\uFEFF/, "").replace(/\r\n?/g, "\n");

export async function jumpToPair(vscode) {
    const {workspace,window}=vscode;
    const editor=window.activeTextEditor;
    const doc=editor?.document;
    if (!workspace.isTrusted || !supported(doc?.uri)) return;
    if (doc.isDirty) throw Error("移動元の原稿を先に保存してください。");
    // A command jump selects the entire target. Repeating the command
    // must return from the start of that range, not the next symbol.
    const selectionBefore=editor.selection, pos=selectionBefore.start, version=doc.version;
    const file=doc.uri.fsPath;
    const root=workspace.getWorkspaceFolder(doc.uri)?.uri.fsPath || dirname(file);
    const path=relative(root,file);
    if (outside(path)) throw Error("作業フォルダ外の原稿です。");
    const server=await findServer(workspace.getConfiguration("yumark.sync",doc.uri).get("serverPath"));
    const result=await invoke(server,{root,path:path.split(sep).join("/"), action:"positions",
        position:{line:pos.line,character:pos.character}});
    const current=()=>window.activeTextEditor===editor && doc.version===version &&
        selectionBefore.isEqual(editor.selection);
    if (!current()) return;
    if (result.status!=="positions") throw Error("対応箇所への移動に対応した Fuzukue が必要です。");
    const hit=result.target;
    if (!hit) {
        window.setStatusBarMessage("この文字に対応する箇所がありません。本文や数式を選んでください。",4000);
        return;
    }
    if (!/\.(tex|yu)$/i.test(hit.path) || hit.path.split(/[\\/]/).some(p=>!p || p===".." || p===".") ||
        !result.inputs.includes(hit.path)) throw Error("対応する原稿を確認できません。");
    const dest=join(root,hit.path);
    if (outside(relative(await realpath(root),await realpath(dest)))) throw Error("作業フォルダ外の原稿です。");
    const target=await workspace.openTextDocument(dest);
    const [a,b]=await Promise.all([readFile(file),readFile(dest)]);
    if (!current()) return;
    if (unsaved(workspace.textDocuments,{inputs:result.inputs,files:[]},root) ||
        digest(a)!==result.opened_revision || digest(b)!==hit.revision ||
        normal(doc.getText())!==normal(a.toString()) || normal(target.getText())!==normal(b.toString())) {
        throw Error("原稿が変わりました。保存または再読み込みしてから移動してください。");
    }
    const selection=new vscode.Range(hit.start.line,hit.start.character,hit.end.line,hit.end.character);
    const visible=window.visibleTextEditors.find(e=>e.document===target);
    await window.showTextDocument(target,{viewColumn:visible?.viewColumn,selection,preview:false});
}

export function registerSync(vscode, context) {
    const {window, workspace} = vscode;
    const inspect = diffs(vscode, context);
    const button = window.createStatusBarItem("yumark.syncButton", vscode.StatusBarAlignment.Right, 99);
    button.command = "yumark.sync";
    button.name = "TeX ↔ Yumark";
    button.tooltip = "TeX ↔ Yumark を同期";
    let running = false;
    const pending = new Map();
    const seen = new Map();
    const watcher = subscriptions(vscode, context, sync);
    function update() {
        button.text = running ? "$(sync~spin) 同期中" : "$(sync) 同期";
        if (workspace.isTrusted && supported(window.activeTextEditor?.document.uri)) button.show();
        else button.hide();
    }
    const choose = async conflict => {
        const options = ["tex","yumark"].map(side => ({
            side,
            label: side === "tex" ? "TeX を採用" : "Yumark を採用",
            detail: conflict.left.split("\n").at(-1) + "【" + (conflict[side] || "削除") + "】" + conflict.right.split("\n")[0],
        }));
        return (await window.showQuickPick(options, {
            title: "競合 " + (conflict.index + 1) + "  どちらの変更を残しますか？",
            placeHolder: "Esc で中止すると、どちらのファイルも変更しません",
            ignoreFocusOut: true,
        }))?.side;
    };
    async function sync(uri, mode) {
        if (!workspace.isTrusted || !supported(uri)) return;
        const following = mode === "follow";
        const automatic = following || mode === "save";
        const config = workspace.getConfiguration("yumark.sync", uri);
        const behavior = config.get("follow", "update");
        if (mode === "save" && !config.get("onSave")) return;
        if (following && (behavior === "off" || !watcher.opened(uri))) return;
        if (automatic && /\.yu$/i.test(uri.fsPath) && !await exists(uri.fsPath + ".map.json")) return;
        if (running) {
            if (!automatic && !["save","follow"].includes(running)) {
                window.setStatusBarMessage("別の同期が進行中です。", 3000);
            } else {
                const id = key(uri.fsPath);
                const prev = pending.get(id);
                if (!prev || !automatic || (!following && prev.mode === "follow")) pending.set(id, {uri, mode});
            }
            return;
        }
        const file = uri.fsPath;
        const root = workspace.getWorkspaceFolder(uri)?.uri.fsPath || dirname(file);
        const guard = plan => {
            if (following && (!watcher.opened(uri) || workspace.getConfiguration("yumark.sync", uri).get("follow","update") !== "update")) {
                throw Error("外部更新の追従を停止しました。");
            }
            const dirty = unsaved(workspace.textDocuments, plan, root);
            if (dirty) throw Error("先に保存してください。"+relative(root, dirty.uri.fsPath));
        };
        running = mode;
        if (!following) update();
        try {
            const server = await findServer(config.get("serverPath"));
            let follow;
            if (following) {
                const path = relative(root, file).split(sep).join("/");
                const status = await invoke(server, { root, path, action:"status" });
                if (status.status !== "tracked") { watcher.close(uri); return; }
                await watcher.track(uri, root, status.inputs);
                const id = key(join(root, status.draft));
                if (!status.changed.length && !status.missing.length) { seen.delete(id); return; }
                if (status.version === seen.get(id)) return;
                seen.set(id, status.version);
                const dirty = unsaved(workspace.textDocuments, status, root);
                if (behavior !== "update" || status.missing.length || dirty) {
                    const label = "同期差分を確認";
                    const message = basename(status.entry) + (status.missing.length
                        ? " の入力ファイルが見つかりません。" : " に外部の変更があります。")
                        + (dirty ? " 未保存の編集を残しました。" : "");
                    void window.showInformationMessage(message, label)
                        .then(answer => { if (answer === label) void sync(uri,"diff"); });
                    return;
                }
                follow = status.version;
                update();
            }
            const result = await synchronize({
                root, file, guard, call: request => invoke(server, request),
                pairedOnly: automatic, follow,
                choose: automatic ? undefined : choose,
                inspect: mode === "diff" ? inspect : undefined,
            });
            if (!result) return;
            if (result.status === "conflict") {
                const label = "競合を解決";
                window.showWarningMessage("両方で同じ箇所が変更されたため同期を止めました。", label)
                    .then(answer => { if (answer === label) void sync(uri,"manual"); });
                return result;
            }
            if (result.status === "clean") {
                if (!automatic) window.setStatusBarMessage("$(check) TeX と Yumark は同期済みです。",4000);
                return result;
            }
            const manuscripts = result.files.filter(f => /\.(yu|tex)$/i.test(f.path));
            const names = manuscripts.map(f => basename(f.path)).join("、") || "対応表";
            const pendingChanges = result.outgoing ? "  自分の変更は［同期］で TeX に反映" : "";
            window.setStatusBarMessage("$(check) " + (following ? "TeX の変更を反映  " : "同期完了  ") + names + pendingChanges, 6500);
            if (behavior !== "off") watcher.schedule(uri);
            const created = manuscripts.find(f => f.new && f.path === result.draft);
            if (created && !automatic) {
                await window.showTextDocument(vscode.Uri.file(join(root,created.path)), {
                    viewColumn:vscode.ViewColumn.Beside, preview:false,
                });
            }
            return result;
        } catch (error) {
            const message = "同期できません。 " + error.message;
            if (following && !config.get("serverPath")
                && error.message.startsWith("Fuzukue v3 が見つかりません")) return;
            if (automatic) window.setStatusBarMessage("$(warning) " + message, 8000);
            else void window.showErrorMessage(message);
        } finally {
            running = false;
            update();
            const item = pending.entries().next().value;
            if (item) {
                pending.delete(item[0]);
                void sync(item[1].uri, item[1].mode);
            }
        }
    }
    const command = mode => uri => sync(uri || window.activeTextEditor?.document.uri,mode);
    context.subscriptions.push(
        button,
        vscode.commands.registerCommand("yumark.sync",command("manual")),
        vscode.commands.registerCommand("yumark.syncPreview",command("diff")),
        vscode.commands.registerCommand("yumark.jumpToPair",()=>
            jumpToPair(vscode).catch(e=>{ void window.showWarningMessage(e.message); })),
        workspace.onDidSaveTextDocument(doc => { void sync(doc.uri,"save"); }),
        window.onDidChangeActiveTextEditor(update),
    );
    update();
}
