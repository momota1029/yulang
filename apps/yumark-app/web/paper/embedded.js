// Only read closed data blocks in this response. The HTML parser may
// already expose a script element while its base64 text is incomplete.
const parts = [];
const decoded = [];
const parent = document.currentScript.parentNode;

async function readPart(index) {
    const find = () => parent.querySelector("script[data-paper-rest='" + index + "']");
    if (document.readyState === "loading" && !find()?.nextElementSibling) {
        await new Promise(done => {
            const check = () => {
                if (document.readyState === "loading" && !find()?.nextElementSibling) return;
                observer.disconnect();
                document.removeEventListener("DOMContentLoaded", check);
                done();
            };
            const observer = new MutationObserver(check);
            observer.observe(parent, {childList: true});
            document.addEventListener("DOMContentLoaded", check, {once: true});
        });
    }
    const block = find();
    if (!block) return null;
    decoded[index] = await decode(block.textContent);
    block.remove();
}

// An interrupted transfer must not disable the choices already received.
function part(index) {
    return parts[index] ??= readPart(index).catch(() => null);
}

function primeParts() {
    for (const block of parent.querySelectorAll("script[data-paper-rest]")) {
        part(Number(block.dataset.paperRest));
    }
}

function fill(changes) {
    for (const change of changes) {
        if (!Array.isArray(change[1])) continue;
        const [id, index] = change[1];
        if (!decoded[id]) return false;
        const html = decoded[id][index];
        if (typeof html !== "string") throw Error("Missing typeset fragment");
        change[1] = html;
    }
    return true;
}

load.more = changes => {
    // A drag over decoded alternatives needs no additional async turn.
    if (fill(changes)) return;
    const pending = [];
    for (const [, ref] of changes) {
        if (Array.isArray(ref)) pending[ref[0]] = part(ref[0]);
    }
    return Promise.all(pending).then(() => fill(changes));
};
