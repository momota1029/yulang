// Slide numbers belong to the manuscript. The renderer maps each one to
// a half-open range of output pages, one for each reveal.
export function navigation(t, paint) {
    const $ = id => document.getElementById(id);
    const bar = $("slides"), list = $("slide-list"), toggle = $("slide-toggle");
    const back = $("slide-prev"), next = $("slide-next");
    let slides = [], slide = 0, step = 0;

    function open(value) {
        list.hidden = !value;
        toggle.setAttribute("aria-expanded", String(value));
    }

    function select(index, stage) {
        if (!slides.length) return;
        slide = Math.min(index, slides.length - 1);
        const {first, end} = slides[slide];
        step = Math.min(stage, end - first - 1);
        back.disabled = first + step === 0;
        next.disabled = first + step === slides.at(-1).end - 1;
        $("slide-index").textContent = t("スライド ", "Slide ") + (slide + 1) + " / " + slides.length;
        $("slide-step").textContent = t("段階 ", "Step ") + (step + 1) + " / " + (end - first);
        list.querySelector("[aria-current]")?.removeAttribute("aria-current");
        const item = list.children[slide];
        item.setAttribute("aria-current", "true");
        if (!list.hidden && (item.offsetTop < list.scrollTop ||
            item.offsetTop + item.offsetHeight > list.scrollTop + list.clientHeight)) {
            list.scrollTop = item.offsetTop;
        }
    }

    function turn(index, stage) {
        select(index, stage);
        $("desk").scrollTo(0, 0);
        paint();
    }

    back.onclick = () => {
        if (step > 0) turn(slide, step - 1);
        else if (slide > 0) turn(slide - 1, Infinity);
    };
    next.onclick = () => {
        if (step + 1 < slides[slide].end - slides[slide].first) turn(slide, step + 1);
        else if (slide + 1 < slides.length) turn(slide + 1, 0);
    };
    toggle.onclick = () => {
        open(list.hidden);
        select(slide, step);
    };
    list.addEventListener("keydown", event => {
        if (event.key === "Escape") {
            open(false);
            toggle.focus();
        }
    });

    return {
        position: () => ({slide, step}),
        sync(items = []) {
            bar.hidden = !items.length;
            if (!items.length) {
                slide = step = 0;
                open(false);
            }
            // A prose edit usually leaves the outline identical. Preserve
            // scroll and keyboard focus when the old buttons still apply.
            const changed = slides.length !== items.length || slides.some((s, i) =>
                s.title !== items[i].title || s.first !== items[i].first || s.end !== items[i].end);
            slides = items;
            if (changed) {
                list.replaceChildren(...items.map(({title, first, end}, index) => {
                    const item = document.createElement("button");
                    const name = document.createElement("span"), count = document.createElement("small");
                    name.textContent = title || t("無題", "Untitled");
                    const n = end - first;
                    count.textContent = t(n + " 段階", n + (n === 1 ? " step" : " steps"));
                    item.append(String(index + 1), name, count);
                    item.title = name.textContent;
                    item.onclick = () => turn(index, 0);
                    return item;
                }));
            }
            select(slide, step);
        },
    };
}
