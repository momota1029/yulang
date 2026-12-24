// All targets were checked by the publisher. Keep only the current
// page in the document. Other pages are inert template fragments.
const pages = [document.createDocumentFragment(),
    ...[...document.querySelectorAll("template")].map(t => t.content)];
let current = 0;
root.onclick = ({target}) => {
    const button = target.closest("button[data-next]");
    if (!button) return;
    const next = Number(button.dataset.next);
    if (next === current) return;
    pages[current].append(...root.children);
    root.append(pages[next]);
    current = next;
    layout();
    const focus = [...root.querySelectorAll("button")].find(b => b.dataset.id === button.dataset.id);
    (focus ?? root).focus({preventScroll: true});
};
