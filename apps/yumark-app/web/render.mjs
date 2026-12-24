// The first frame is real, readable HTML, including the contents of
// every Inbox. No JSON copy of the screen is needed to activate it.
export function render({screen, next}) {
    function node({kind, id, title, children, action, value, text}) {
        const key = id === undefined ? "" : ' data-id="' + escape(id) + '"';
        if (children) {
            const label = kind === "inbox" ? ' data-title="' + escape(title) + '"' : "";
            return '<section class="' + kind + '"' + key + label + ">" + children.map(node).join("") + "</section>";
        }
        if (kind === "button") {
            const page = next ? ' data-next="' + next[id] + '"' : "";
            return '<button class="button"' + key + page + ">" + escape(title) + "</button>";
        }
        if (kind === "editor") {
            const attrs = ' class="editor" aria-label="' + escape(id) + '"' + key;
            // HTML strips a single initial line feed in textarea content.
            if (action) return "<textarea" + attrs + ' readonly data-action="' + escape(action)
                + '">' + "\n" + escape(value) + "</textarea>";
            return "<output" + attrs + ">" + escape(value) + "</output>";
        }
        return '<p class="text">' + escape(text) + "</p>";
    }
    return screen.map(node).join("");
}

export function escape(text) {
    if (text.includes("\0")) throw Error("NUL cannot be represented in a static HTML screen.");
    return text.replaceAll("&", "&amp;").replaceAll("<", "&lt;").replaceAll(">", "&gt;")
        .replaceAll('"', "&quot;").replaceAll("\r", "&#13;");
}
