// The draft and the downloadable file use the same format. No fonts,
// compiler state, generated output or file system paths are persisted.
const key = "yumark:draft:1:" + location.pathname;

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

export function archive(files, active, replace) {
    const names = Object.keys(files);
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
            localStorage.setItem(key, encode());
            draft.textContent = "下書き保存済み";
            pending = false;
        } catch {
            draft.textContent = "下書き未保存 · ファイルに保存";
        }
    }

    function edit() {
        generation++;
        changed = pending = true;
        draft.textContent = "下書き保存待ち";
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
            if (id === generation) alert("原稿を開けません。Yumark の原稿ファイル（.yumark.json）が必要です。");
            return;
        }
        if (id !== generation) return;
        if (changed && !confirm("編集中の原稿と下書きを、選んだファイルで置き換える？")) return;
        replace(book);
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

    let saved;
    try {
        saved = localStorage.getItem(key);
        if (saved !== null) {
            replace(decode(saved, names));
            changed = true;
            draft.textContent = "下書きを復元";
        }
    } catch {
        draft.textContent = saved == null ? "下書き保存不可 · ファイルに保存" : "下書きの形式を確認";
    }
    open.disabled = save.disabled = false;
    return edit;
}
