// The draft and the downloadable file use the same format. No fonts,
// compiler state, generated output or file system paths are persisted.
// Existing drafts belong to the original Japanese sample.
export const draftKey = (lang, path = location.pathname) => "yumark:draft:1:" + (lang === "ja" ? "" : "en:") + path;

// Files live beside main.yu. Only the lowercase .yu suffix denotes source
// in the compiler and in the editor's definition and completion requests.
function validName(name) {
    if (/[/\\\x00-\x1f]/.test(name) || name.lastIndexOf(".") <= 0) return false;
    return name.endsWith(".yu") || /\.(bib|toml|txt|csv)$/i.test(name);
}

export const filenames = ["main.yu", "introduction.yu", "method.yu", "conclusion.yu", "experiment.yu"];

export function decode(text, names = filenames) {
    const {format, version, files, active} = JSON.parse(text);
    if (format !== "yumark" || version !== 1 || typeof active !== "string" ||
        !Object.hasOwn(files, active) || !names.every(name => Object.hasOwn(files, name)) ||
        !Object.keys(files).every(name => typeof files[name] === "string" && validName(name))) {
        throw Error("invalid manuscript");
    }
    for (const name of Object.keys(files)) files[name] = files[name].replace(/\r\n?/g, "\n");
    return {files, active};
}

export function archive(files, active, replace, samples, addFile, project) {
    const names = Object.keys(samples.ja);
    const books = new Map();
    let language;
    const message = (ja, en) => language === "en" ? en : ja;
    const encode = () => JSON.stringify({format: "yumark", version: 1, active: active(), files});
    const $ = id => document.getElementById(id);
    const draft = $("draft");
    const picker = $("picker");
    const save = $("save");
    const open = $("open");
    let timer, changed = false, pending = false, generation = 0;

    function flush() {
        if (project) return project.flush();
        if (!pending) return;
        clearTimeout(timer);
        try {
            localStorage.setItem(draftKey(language), encode());
            draft.textContent = message("下書き保存済み", "Draft saved");
            pending = false;
        } catch {
            draft.textContent = message("下書き未保存 · ファイルに保存", "Draft not saved · Save to file");
        }
    }

    function edit() {
        generation++;
        if (project) return project.edit({files, active: active()});
        changed = pending = true;
        draft.textContent = message("下書き保存待ち", "Saving draft…");
        clearTimeout(timer);
        timer = setTimeout(flush, 300);
    }

    // This must also work when the current (possibly obsolete) manuscript
    // cannot be typeset. Reload just this frame, leaving the code tab intact.
    if (!project) $("reset").onclick = () => {
        if (!confirm(message(
            "この Playground の日英両方の Yumark 下書きと設定を消し、見本に戻します。未保存の編集は失われます。初期化しますか？",
            "Erase both Japanese and English Yumark drafts and settings in this Playground? Unsaved changes will be lost."))) return;
        try {
            for (const key of [draftKey("ja"), draftKey("en"), "yumark:theme", "yumark:language"]) {
                localStorage.removeItem(key);
            }
        } catch {
            draft.textContent = message("保存領域にアクセスできません", "Storage is unavailable");
            return;
        }
        generation++;
        clearTimeout(timer);
        pending = false; // pagehide must not write the broken draft back
        books.clear();
        location.reload();
    };
    addEventListener("pagehide", flush);
    document.addEventListener("visibilitychange", () => { if (document.hidden) flush(); });
    if (!project) open.onclick = () => picker.click();
    if (!project) picker.onchange = async () => {
        const file = picker.files[0];
        if (!file) return;
        picker.value = "";
        const id = ++generation;
        let book;
        try {
            const bytes = await file.arrayBuffer();
            book = decode(new TextDecoder("utf-8", {fatal: true}).decode(bytes), names);
        } catch {
            if (id === generation) alert(message("原稿を開けません。Yumark の原稿ファイル（.yumark.json）が必要です。", "Choose a valid Yumark manuscript (.yumark.json)."));
            return;
        }
        if (id !== generation) return;
        if (changed && !confirm(message("編集中の原稿と下書きを、選んだファイルで置き換える？", "Replace this manuscript and its draft with the selected file?"))) return;
        replace(book, true);
        edit();
        changed = false;
        flush();
    };

    const dialog = $("create-file"), field = $("file-name"), error = $("name-error");
    const invalidName = () => message(
        "フォルダ名を含めず、.yu、.bib、.toml、.txt、.csv のいずれかを使ってください。",
        "Use .yu, .bib, .toml, .txt or .csv and omit the folder name.");
    const fileName = () => {
        const name = field.value.trim();
        return name.includes(".") ? name : name + ".yu";
    };
    function showOptions() {
        error.hidden = true;
        const name = field.value.trim() ? fileName() : field.placeholder;
        // Only suggest an embed command for a simple module name.
        $("chapter-option").hidden = !/^[\p{L}_][\p{L}\p{M}\p{N}_]*\.yu$/u.test(name);
        $("embed-line").textContent = "\\embed mod " + name.slice(0, -3);
    }
    $("new-file").onclick = () => {
        field.form.reset();
        showOptions();
        dialog.showModal();
    };
    $("cancel").onclick = () => dialog.close();
    field.oninput = showOptions;
    field.form.onsubmit = event => {
        event.preventDefault();
        const name = fileName();
        if (!validName(name) || Object.hasOwn(files, name)) {
            error.textContent = validName(name)
                ? message(name + " はすでにあります。", name + " already exists.") : invalidName();
            error.hidden = false;
            field.select();
            return;
        }
        dialog.close();
        const chapter = !$("chapter-option").hidden && $("chapter").checked;
        addFile(name, chapter ? "emit manuscript::get()\n\n...\n\n" : "", chapter);
        edit();
    };

    $("attach").onclick = () => $("attachment").click();
    $("attachment").onchange = async event => {
        const input = event.target.files[0];
        event.target.value = "";
        if (!input) return;
        const name = input.name;
        if (!validName(name)) return alert(invalidName());
        const id = ++generation;
        let text;
        try {
            text = new TextDecoder("utf-8", {fatal: true}).decode(await input.arrayBuffer());
        } catch {
            if (id === generation) alert(message("UTF-8 のファイルを読み込めませんでした。", "Cannot read the file as UTF-8."));
            return;
        }
        if (id !== generation) return;
        if (Object.hasOwn(files, name) && !confirm(message(name + " を置き換える？", "Replace " + name + "?"))) return;
        addFile(name, text.replace(/\r\n?/g, "\n"));
        edit();
    };

    save.onclick = () => {
        const link = document.createElement("a");
        link.href = URL.createObjectURL(new Blob([encode()], {type: "application/json"}));
        link.download = (project?.filename ?? "manuscript") + ".yumark.json";
        link.click();
        setTimeout(() => URL.revokeObjectURL(link.href), 30000);
        flush();
    };
    addEventListener("keydown", event => {
        if ((event.ctrlKey || event.metaKey) && event.key.toLowerCase() === "s") {
            event.preventDefault();
            save.click();
        }
    });

    function switchTo(next) {
        dialog.close();
        generation++; // Ignore an unfinished file picker read from the other language.
        if (project) {
            language = next;
            replace(project.book);
            return;
        }
        if (language) {
            flush();
            // Keep the text even if persistent storage was denied or full.
            books.set(language, {
                book: {files: {...files}, active: active()}, changed, pending, status: draft.textContent,
            });
        }
        language = next;
        const previous = books.get(next);
        if (previous) {
            changed = previous.changed;
            pending = previous.pending;
            draft.textContent = previous.status;
            replace(previous.book);
            books.delete(next);
            return;
        }
        let saved, book = {files: samples[next], active: "main.yu"};
        changed = pending = false;
        draft.textContent = message("下書きをブラウザに自動保存", "Autosave in browser");
        try {
            saved = localStorage.getItem(draftKey(next));
            if (saved !== null) {
                book = decode(saved, names);
                changed = true;
                draft.textContent = message("下書きを復元", "Draft restored");
            }
        } catch {
            draft.textContent = saved == null
                ? message("下書き保存不可 · ファイルに保存", "Autosave unavailable · Save to file")
                : message("下書きの形式を確認", "Invalid draft format");
        }
        replace(book);
    }
    open.disabled = Boolean(project);
    save.disabled = $("new-file").disabled = $("attach").disabled = false;
    return {edit, switchTo};
}
