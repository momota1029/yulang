import {maxProjects, maxZip, maxSource} from "./limits.js";
import {decode, draftKey, filenames} from "../archive.js";
import {add, load, change, discard, folder} from "./library.js";
import {$, button, editorURL, el, lang, t} from "./ui.js";

const modal = $("modal"), fields = $("fields"), feedback = $("feedback"), submit = $("submit");
const form = modal.querySelector("form");
const storageError = t("保存できません。空き容量とブラウザの設定を確認してください。",
    "Unable to save. Check your browser settings and available space.");
const tooLarge = t("容量の上限を超えました。原稿を分けてください。", "Size limit exceeded. Try a smaller selection.");

function report(text, error = false) {
    feedback.hidden = !text;
    feedback.textContent = text;
    feedback.classList.toggle("error", error);
}

function describeError(e) {
    if (e.code === "TOO_LARGE") return tooLarge;
    if (e.code === "NO_SOURCE") return t("原稿がありません。原稿を含む ZIP を選んでください。", "Choose a ZIP that includes sources.");
    if (e.name === "ConstraintError") return t("同じ名前のフォルダがあります。", "This folder already exists.");
    if (e.message === "unavailable") return t("一覧を更新してやり直してください。", "Refresh the list and try again.");
    if (e.project) {
        const site = e.site ? " (" + e.site.file + ", " + e.site.line + ")" : "";
        return e.project.name + site + "\n" + e.message + "\n" +
            t("原稿だけなら組版せずに保存できます。", "Choose sources only to save without typesetting.");
    }
    return e.display || storageError;
}

function prompt(title, label, run, {danger = false, cancellable = false} = {}) {
    $("dialog-title").textContent = title;
    fields.replaceChildren();
    report("");
    submit.hidden = !run;
    submit.disabled = false;
    submit.className = danger ? "danger" : "primary";
    submit.textContent = label;
    let task;
    function cancel(e) {
        e.preventDefault();
        if (task) task.abort();
        else modal.close();
    }
    $("close").onclick = $("cancel").onclick = modal.oncancel = cancel;
    form.onsubmit = async event => {
        event.preventDefault();
        if (task || !run) return;
        task = new AbortController();
        report("");
        fields.inert = submit.disabled = true;
        $("close").disabled = $("cancel").disabled = !cancellable;
        try {
            await run(task.signal);
            modal.close();
        } catch (error) {
            if (task.signal.aborted) modal.close();
            else report(describeError(error), true);
        } finally {
            fields.inert = submit.disabled = $("close").disabled = $("cancel").disabled = false;
            task = null;
        }
    };
    if (!modal.open) modal.showModal();
}

function field(label, node) {
    const wrapper = el("label", label);
    wrapper.append(node);
    fields.append(wrapper);
    return node;
}

function nameField(label, value = "") {
    const input = field(label, el("input"));
    input.required = true;
    input.pattern = ".*\\S.*";
    input.maxLength = 120;
    input.value = value;
    input.focus();
    input.select();
    return input;
}

function choose(label, options, initial) {
    const select = field(label, el("select"));
    for (const [value, name] of options) select.add(new Option(name, value));
    select.value = initial;
    return select;
}

function destination(folders, current) {
    return choose(t("フォルダ", "Folder"), [
        ["", t("未分類", "No folder")], ...folders.map(name => [name, name]),
    ], current);
}

// The public preview and the embedded Playground historically save to
// different paths, even though they serve the same HTML.
const drafts = new Map([
    ["preview", ["../", t("組版プレビューの下書きのコピー", "Copy of preview draft")]],
    ["draft", ["../index.html", t("Playground の下書きのコピー", "Copy of Playground draft")]],
]);
function savedDraft(type) {
    return localStorage.getItem(draftKey(lang, new URL(drafts.get(type)[0], location.href).pathname));
}

async function template(type) {
    if (drafts.has(type)) return {...decode(savedDraft(type)), lang};
    const locale = type === "empty" ? lang : type;
    const book = {active: "main.yu", files: {}, lang: locale};
    for (const name of filenames) book.files[name] = "";
    const read = async name => {
        const response = await fetch("../" + (locale === "ja" ? "" : "en/") + name);
        if (!response.ok) throw Error("template");
        book.files[name] = (await response.text()).replace(/\r\n?/g, "\n");
    };
    if (type === "empty") {
        await read("main.yu");
        const head = book.files["main.yu"].split("\n...\n")[0];
        book.files["main.yu"] = head + "\n...\n\n\\title: " + t("無題", "Untitled") + "\n\n" +
            t("ここから本文を書き始めます。", "Start writing here.") + "\n";
    } else await Promise.all(filenames.map(read));
    return book;
}

export function create(folders, current, start = "empty") {
    prompt(t("新規プロジェクト", "New project"), t("作成して開く", "Create and open"), async () => {
        const book = await template(type.value).catch(() => {
            throw {display: t("ひな形を読み込めません。", "Unable to read the template.")};
        });
        const [id] = await add([{...book, name: name.value.trim(), folder: dest.value}]);
        location.href = editorURL(id);
    });
    const options = [["empty", t("白紙の原稿", "Blank page")], ["ja", t("日本語の論文", "Japanese article")],
        ["en", t("英語の論文", "English article")]];
    try {
        for (const [key, [, label]] of drafts) {
            if (savedDraft(key)) options.push([key, label]);
        }
    } catch {} // The sample editor can be used without localStorage.
    const name = nameField(t("プロジェクト名", "Project name"), t("無題", "Untitled"));
    const type = choose(t("テンプレート", "Template"), options, start);
    const dest = destination(folders, current);
}

export function editFolder(previous, refresh) {
    const title = previous ? t("フォルダ名を変更", "Rename folder") : t("新しいフォルダ", "New folder");
    prompt(title, previous ? t("変更", "Rename") : t("作成", "Create"), async () => {
        const name = input.value.trim();
        if (previous !== name) await folder(name, previous);
        await refresh(name);
    });
    const input = nameField(t("フォルダ名", "Folder name"), previous);
}

export function removeFolder(name, refresh) {
    prompt(t("フォルダを削除", "Remove folder"), t("削除", "Remove"), async () => {
        await folder("", name);
        await refresh("");
    }, {danger: true});
    fields.append(el("p", t("「" + name + "」を削除し、中のプロジェクトを未分類に戻します。",
        "Remove “" + name + "” and keep its projects without a folder.")));
}

export function move(ids, folders, refresh) {
    prompt(t("フォルダに移動", "Move to folder"), t("移動", "Move"), async () => {
        const name = input.value.trim() || dest.value;
        await change(ids, {folder: name});
        await refresh(name);
    });
    const dest = destination(folders, "");
    const input = field(t("または新しいフォルダ名", "Or create a new folder"), el("input"));
    input.maxLength = 120;
}

export function erase(ids, permanent, refresh) {
    const title = permanent ? t("完全に削除", "Delete permanently") : t("ゴミ箱に移動", "Move to trash");
    prompt(title, title, async () => {
        if (permanent) await discard(ids);
        else await change(ids, {trashed: true});
        await refresh();
    }, {danger: true});
    fields.append(el("p", permanent
        ? t(ids.length + " 件を完全に削除します。元に戻せません。", "Permanently delete " + ids.length + " project(s)? This cannot be undone.")
        : t(ids.length + " 件をゴミ箱に移します。後で元に戻せます。", "Move " + ids.length + " project(s) to trash? You can restore them later.")));
}

export function options(project, folders, refresh) {
    const {name, id} = project;
    function rename(copy) {
        prompt(copy ? t("複製", "Duplicate") : t("名前を変更", "Rename"), t("保存", "Save"), async () => {
            const title = input.value.trim();
            if (copy) {
                const [source] = await load([id]);
                await add([{...source, name: title}]);
                await refresh(project.folder);
            } else {
                await change([id], {name: title});
                await refresh();
            }
        });
        const input = nameField(t("プロジェクト名", "Project name"), copy ? (name.slice(0, 112) + t("のコピー", " copy")) : name);
    }
    prompt(name, "", null);
    fields.append(
        button(t("名前を変更", "Rename"), "edit", () => rename(false)),
        button(t("複製", "Duplicate"), "copy", () => rename(true)),
        button(t("移動", "Move"), "folder", () => move([id], folders, refresh)),
        button(t("ダウンロード", "Download"), "download", () => download([id])),
        button(t("ゴミ箱に移動", "Move to trash"), "trash", () => erase([id], false, refresh)),
    );
    fields.firstChild.focus();
}

export function download(ids) {
    prompt(t("一括ダウンロード", "Download projects"), t("ZIP を保存", "Save ZIP"), async signal => {
        if (ids.length > maxProjects) throw {code: "TOO_LARGE"};
        const projects = await load(ids);
        const {bundle} = await import("./bundle.js").catch(() => {
            throw {display: t("ZIP の作成に必要なファイルを読み込めません。", "Could not load the ZIP library.")};
        });
        let pdfs;
        if (pdf.checked) {
            const {renderPDFs} = await import("./print.js");
            pdfs = await renderPDFs(projects, {
                signal, progress: (project, i) => report((i + 1) + " / " + ids.length + "　" + project.name),
            });
        }
        signal.throwIfAborted();
        report(t("ZIP を作成中…", "Preparing ZIP…"));
        const zip = await bundle(projects, {source: source.checked, pdfs});
        signal.throwIfAborted();
        const a = el("a");
        a.href = URL.createObjectURL(zip);
        a.download = "Yumark-" + new Date().toISOString().slice(0, 10) + ".zip";
        a.click();
        setTimeout(() => URL.revokeObjectURL(a.href), 30000);
    }, {cancellable: true});
    fields.append(el("p", t(ids.length + " 件のプロジェクトを 1 つの ZIP にまとめます。",
        "Save " + ids.length + " project(s) together in one ZIP.")));
    function include(title, info, checked) {
        const box = el("input");
        box.type = "checkbox";
        box.checked = checked;
        box.onchange = () => { submit.disabled = !(source.checked || pdf.checked); };
        const row = el("label", undefined, "check");
        const words = el("span", title);
        words.append(el("small", info));
        row.append(box, words);
        fields.append(row);
        return box;
    }
    const source = include(t("原稿一式", "Source files"), t("添付資料とフォルダ名を含み、別の端末でも開けます。",
        "Manuscripts, attachments and folders. Restore on another device."), true);
    const pdf = include(t("組版済み PDF", "Typeset PDFs"), t("原稿ごとに組版します。PDF だけでは復元できません。",
        "Typeset each saved project. PDFs alone cannot be restored."), false);
}

export function importFiles(files, current, done) {
    prompt(t("原稿を取り込む", "Import projects"), t("取り込む", "Import"), async () => {
        const entries = [];
        if (files.reduce((sum, file) => sum + file.size, 0) > maxZip) throw {code: "TOO_LARGE"};
        try {
            const {unbundle} = await import("./bundle.js");
            for (const file of files) {
                if (/\.zip$/i.test(file.name)) {
                    entries.push(...await unbundle(file, decode));
                } else {
                    if (file.size > maxSource) throw {code: "TOO_LARGE"};
                    const name = file.name.replace(/(\.yumark)?\.json$/i, "").trim().slice(0, 120) || t("無題", "Untitled");
                    const text = new TextDecoder("utf-8", {fatal: true}).decode(await file.arrayBuffer());
                    entries.push({...decode(text), name, folder: current, lang});
                }
                if (entries.length > maxProjects) throw {code: "TOO_LARGE"};
            }
        } catch (e) {
            if (e.code === "TOO_LARGE" || e.code === "NO_SOURCE") throw e;
            throw {display: t("Yumark の原稿または原稿を含む ZIP を選んでください。", "Choose a valid Yumark manuscript or source ZIP.")};
        }
        await add(entries);
        await done(entries.length);
    });
    fields.append(el("p", files.map(f => f.name).join("、")), el("small", t("新しいプロジェクトとして追加します。同名の原稿も上書きしません。",
        "Each manuscript becomes a new project. Existing work is kept.")));
}
