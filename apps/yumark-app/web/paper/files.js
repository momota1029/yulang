// A local file fills its own textarea. No path is passed to the
// checked program. A later keystroke, file or reset cancels this read.
async function openFile(field, files) {
    const task = {};
    readError = "";
    reading.set(field, task);
    composing.delete(field);
    edit();
    let text;
    try {
        if (files.length !== 1) throw Error();
        const bytes = await files[0].arrayBuffer();
        text = new TextDecoder("utf-8", {fatal:true}).decode(bytes);
        if (text.includes("\0")) throw Error();
    } catch {
        if (reading.get(field) !== task) return;
        reading.delete(field);
        readError = "UTF-8 のテキストファイルを一つ選んでください。";
        edit();
        return;
    }
    if (reading.get(field) !== task) return;
    reading.delete(field);
    field.value = text;
    imported.set(field, {text, value:field.value});
    edit();
}

for (const group of panel.querySelectorAll("[data-text]")) {
    const field = group.querySelector("textarea");
    group.querySelector("[data-open]").onclick = () => {
        const choice = document.createElement("input");
        choice.type = "file";
        choice.onchange = () => {
            if (choice.files.length) openFile(field, choice.files);
        };
        choice.click();
    };
    group.addEventListener("dragover", e => {
        if (e.dataTransfer?.types.includes("Files")) e.preventDefault();
    });
    group.addEventListener("drop", e => {
        if (!e.dataTransfer?.files.length) return;
        e.preventDefault();
        openFile(field, e.dataTransfer.files);
    });
}
