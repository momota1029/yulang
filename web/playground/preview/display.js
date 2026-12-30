// The Playground owns both settings when embedded. A downloaded preview
// also works without a parent, a web server or access to localStorage.
const root = document.documentElement;
const host = window.frameElement?.id === "yumark" ? window.frameElement.ownerDocument.documentElement : null;
const theme = document.getElementById("theme");
const language = document.getElementById("language");
const media = matchMedia("(prefers-color-scheme: dark)");

export const text = (ja, en) => root.lang === "en" ? en : ja;

function setting(name) {
    try { return localStorage.getItem("yumark:" + name); } catch { return null; }
}

export function display(switchBook, project) {
    const labels = [];
    for (const [attr, field] of [["data-en", "textContent"], ["data-en-label", "ariaLabel"], ["data-en-title", "title"]]) {
        for (const node of document.querySelectorAll("[" + attr + "]")) {
            const ja = node[field], en = node.getAttribute(attr);
            labels.push(() => { node[field] = text(ja, en); });
        }
    }

    let active;
    function sync() {
        const choice = host?.dataset.resolvedTheme ?? theme.value;
        const resolved = choice === "system" ? (media.matches ? "dark" : "light") : choice;
        root.dataset.resolvedTheme = root.style.colorScheme = resolved;
        const next = project?.ui ?? host?.lang ?? language.value;
        if (next === active) return;
        root.lang = active = next;
        document.title = "Yumark · " + (project?.name ?? text("組版プレビュー", "Typesetting preview"));
        // The standalone HTML and the other local demos have no project list.
        if (!host && !project && !globalThis.yumarkFiles && new URL(".", location.href).pathname.endsWith("/yumark/")) {
            const projects = document.getElementById("projects-link");
            projects.href = "./projects/index.html?lang=" + next;
            projects.hidden = false;
        }
        for (const translate of labels) translate();
        switchBook(next);
    }

    if (host) {
        new MutationObserver(sync).observe(host, {attributes: true, attributeFilter: ["lang", "data-resolved-theme"]});
    } else {
        for (const field of project ? [theme] : [theme, language]) {
            const stored = setting(field.id);
            if ([...field.options].some(option => option.value === stored)) field.value = stored;
            else if (field === language) field.value = navigator.language.startsWith("ja") ? "ja" : "en";
            field.onchange = () => {
                try { localStorage.setItem("yumark:" + field.id, field.value); } catch {}
                sync();
            };
        }
        document.getElementById("preferences").hidden = false;
        media.addEventListener("change", sync);
    }
    sync();
}
