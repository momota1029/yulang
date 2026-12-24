// Classic scripts also work when a downloaded folder opens via file:.
// Nothing requests either resource until the first click or edit.
async function loadRuntime() {
    try {
        const [code, [source, head, tail]] = await Promise.all(runtimeParts.map(loadPart));
        boot(source, [head, code, tail]);
    } catch {
        // Keep the first event and any newer drafts until the user can
        // fetch both parts. No worker has committed a change yet.
        error("計算用ファイルを読み込めません。");
        statusLine.textContent = "未反映";
        const retry = element("button", "retry", "再試行");
        retry.onclick = () => {
            retry.remove();
            error("");
            statusLine.textContent = "準備中";
            loadRuntime();
        };
        alertBox.append(retry);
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
