// Classic scripts also work when a downloaded folder opens via file:.
// Nothing requests either resource until the first click or edit.
async function loadRuntime() {
    try {
        const [[source, code], state] = await Promise.all(runtimeParts.map(loadPart));
        boot(source, [code, state]);
    } catch {
        runtimeFailed();
    }
}

function loadPart(src) {
    return new Promise((resolve, reject) => {
        const script = document.createElement("script");
        script.src = src;
        script.onload = script.onerror = () => {
            script.remove();
            if (script.payload) resolve(script.payload);
            else reject();
        };
        document.head.append(script);
    });
}
