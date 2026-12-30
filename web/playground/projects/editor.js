import {add, load, save} from "./library.js";

// A project is one manuscript. Changing the editor theme or opening a
// project must never replace either of the Playground's sample drafts.
export async function openProject(id) {
    const $ = key => document.getElementById(key);
    const back = $("back"), draft = $("draft");
    const ui = new URLSearchParams(location.search).get("ui") === "en" ? "en" : "ja";
    back.hidden = false;
    back.href += "?lang=" + ui;
    back.textContent = ui === "en" ? "← Projects" : "← 一覧";
    for (const field of ["open", "reset", "language"]) $(field).hidden = true;
    document.querySelector(".subtitle").hidden = true;
    let project;
    try {
        [project] = await load([id]);
    } catch {
        throw Error(ui === "en" ? "Project unavailable. Return to Projects." : "原稿を開けません。一覧に戻ってください。");
    }
    const {name, lang} = project;
    const t = (ja, en) => ui === "en" ? en : ja;
    const filename = Array.from(name.replace(/[\p{Cc}<>:"/\\|?*]+/gu, "_")).slice(0, 48).join("");
    document.querySelector("h1").textContent = name;
    $("download").download = filename + ".pdf";
    const copy = document.createElement("button");
    copy.hidden = true;
    copy.textContent = t("コピーを保存", "Save a copy");
    draft.before(copy);
    let revision = project.rev, pending, writing;
    draft.textContent = t("このブラウザに自動保存", "Autosave in this browser");

    // Only the latest committed text waits behind a transaction. A stale
    // tab cannot resurrect a discarded project or overwrite another tab.
    async function write() {
        try {
            while (pending) {
                const book = pending;
                await save(id, revision, book);
                revision++;
                if (pending === book) pending = null;
            }
            draft.textContent = t("保存済み", "Saved");
            copy.hidden = true;
            delete draft.dataset.failed;
        } catch (e) {
            draft.dataset.failed = "";
            const conflict = e.message === "conflict" || e.message === "unavailable";
            copy.hidden = !conflict;
            draft.textContent = conflict
                ? t("別の画面で変更あり", "Changed elsewhere")
                : t("未保存 · ファイルに保存", "Not saved · Save a copy");
        } finally {
            writing = null;
        }
    }
    function flush() {
        if (pending) return writing ??= write();
    }
    function edit({files, active}) {
        pending = {files: {...files}, active};
        draft.textContent = t("保存中…", "Saving…");
        flush();
    }
    addEventListener("beforeunload", e => {
        if (pending) {
            e.preventDefault();
            e.returnValue = true;
        }
    });
    copy.onclick = async () => {
        const book = pending;
        if (!book || writing) return;
        copy.disabled = true;
        try {
            // A conflicting edit is a new document, never a forced overwrite.
            await add([{...book, name: name.slice(0, 112) + t("のコピー", " copy"), lang}]);
            if (pending === book) {
                pending = null;
                location.href = back.href;
            }
        } catch {
            draft.textContent = t("未保存 · ファイルに保存", "Not saved · Save to file");
        } finally {
            copy.disabled = false;
        }
    };
    back.onclick = async e => {
        e.preventDefault();
        await flush();
        if (!pending) location.href = back.href;
    };
    return {book: project, name, lang, ui, filename, edit, flush};
}
