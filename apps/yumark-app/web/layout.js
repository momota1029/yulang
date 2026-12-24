const root = document.querySelector("#screen");
const tabs = document.querySelector("nav");
let activeTab;

function element(tag, kind, text) {
    const el = document.createElement(tag);
    el.className = kind;
    if (text !== undefined) el.textContent = text;
    return el;
}

function layout() {
    const panels = [...root.children].filter(el => el.className === "inbox");
    if (!panels.some(el => el.dataset.id === activeTab)) activeTab = panels[0]?.dataset.id;
    root.parentNode.classList.toggle("split", panels.length > 0);
    tabs.hidden = !panels.length;
    tabs.replaceChildren(...panels.map(panel => {
        const {id, title} = panel.dataset;
        panel.hidden = id !== activeTab;
        const tab = element("button", "tab", title);
        tab.setAttribute("aria-pressed", String(!panel.hidden));
        tab.onclick = () => {
            activeTab = id;
            layout();
            tabs.querySelector('[aria-pressed="true"]').focus();
        };
        return tab;
    }));
}

if (self !== top) document.body.classList.add("embedded");
layout();
