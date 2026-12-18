// The draft and the downloadable file use the same format. No fonts,
// compiler state, generated output or file system paths are persisted.
// Existing drafts belong to the original Japanese sample.
const draftKey = lang => "yumark:draft:1:" + (lang === "ja" ? "" : "en:") + location.pathname;

function decode(text, names) {
    const {format, version, files, active} = JSON.parse(text);
    if (format !== "yumark" || version !== 1 || typeof active !== "string" ||
        !Object.hasOwn(files, active) || !names.every(name => Object.hasOwn(files, name)) ||
        !Object.keys(files).every(name => typeof files[name] === "string" &&
            (names.includes(name) || /^[^/\\\x00-\x1f]+\.(?:bib|toml|txt|csv)$/i.test(name)))) {
        throw Error("invalid manuscript");
    }
    for (const name of Object.keys(files)) files[name] = files[name].replace(/\r\n?/g, "\n");
    return {files, active};
}

export function archive(files, active, replace, samples) {
    const names = Object.keys(samples.ja);
    const books = new Map();
    let language;
    const message = (ja, en) => language === "en" ? en : ja;
    const encode = () => JSON.stringify({format: "yumark", version: 1, active: active(), files});
    const draft = document.getElementById("draft");
    const picker = document.getElementById("picker");
    const save = document.getElementById("save");
    const open = document.getElementById("open");
    let timer, changed = false, pending = false, generation = 0;

    function flush() {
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
        changed = pending = true;
        draft.textContent = message("下書き保存待ち", "Saving draft…");
        clearTimeout(timer);
        timer = setTimeout(flush, 300);
    }

    addEventListener("pagehide", flush);
    document.addEventListener("visibilitychange", () => { if (document.hidden) flush(); });
    open.onclick = () => picker.click();
    picker.onchange = async () => {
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
    save.onclick = () => {
        const link = document.createElement("a");
        link.href = URL.createObjectURL(new Blob([encode()], {type: "application/json"}));
        link.download = "manuscript.yumark.json";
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
        generation++; // Ignore an unfinished file picker read from the other language.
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
    open.disabled = save.disabled = false;
    return {edit, switchTo};
}
