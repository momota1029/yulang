async () => {
    const bar = document.querySelector("[data-bounded]");
    const [d, k] = bar.querySelectorAll("input");
    const matches = (a, b) => {
        const [dimension, terms] = bar.querySelectorAll("output");
        const [sphere, cube] = document.querySelectorAll("g[data-paper-slot]");
        return !bar.hidden && !bar.hasAttribute("aria-busy") &&
            +d.value === a && +k.value === b && +k.max === a &&
            +dimension.value === a && +terms.value === b &&
            sphere.textContent.endsWith("d = " + a) && cube.textContent.endsWith("k = " + b);
    };
    async function wait(a, b) {
        for (let i = 0; i < 250 && !matches(a, b); i++)
            await new Promise(done => setTimeout(done, 10));
        if (!matches(a, b)) throw Error("expected d=" + a + " k=" + b);
    }
    await wait(10, 4);
    if (location.hash !== "#d=7&k=3") throw Error("lost the requested link");
    document.querySelector("a[href='#d=7&k=3']").click();
    await wait(7, 3);
    return !document.querySelector("script[src*='yumark-choices-']");
}
