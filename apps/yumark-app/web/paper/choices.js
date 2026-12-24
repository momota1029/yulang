const bar = document.querySelector("[data-choices]");
const buttons = [...bar.children];
const pages = [[...document.querySelectorAll("[data-choice-cell]")],
    ...Array.from(document.querySelectorAll("template"), t => [...t.content.children])];
let active = 0;
buttons.forEach((button, page) => {
    button.onclick = () => {
        if (page === active) return;
        pages[active].forEach((current, i) => current.replaceWith(pages[page][i]));
        buttons[active].setAttribute("aria-pressed", "false");
        button.setAttribute("aria-pressed", "true");
        active = page;
    };
});
bar.hidden = false;
