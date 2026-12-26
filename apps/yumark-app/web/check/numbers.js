async (name, start, end) => {
    const input = document.querySelector("[data-choices] input");
    const label = document.querySelector("[data-choices] output");
    const ratio = (a, b) => {
        let x = a, y = b;
        while (y) [x, y] = [y, x % y];
        return b === x ? String(a / x) : (a / x) + "/" + (b / x);
    };
    const fourth = n => [ratio(3 * (n + 1), n + 3), ratio(6, n + 3)];
    const cassini = n => {
        let a = 0n, b = 1n;
        for (let i = 1; i < n; i++) [a, b] = [b, a + b];
        const p = Number(a) * Number(a + b), q = Number(b) ** 2;
        // Report the exact integers represented by the rounded doubles.
        // The shortest round-tripping decimal may have different digits.
        return [a * (a + b), b * b, n % 2 ? -1 : 1, BigInt(p), BigInt(q), p - q];
    };
    if (input.max !== String(end - start) || input.closest("nav").hidden) throw Error("slider");
    for (let n = start; n <= end; n++) {
        input.valueAsNumber = n - start;
        input.dispatchEvent(new Event("input", {bubbles:true}));
        for (let i = 0; i < 400 && label.value !== "n = " + n; i++)
            await new Promise(r => setTimeout(r, 10));
        const values = name === "fourth" ? fourth(n) : cassini(n);
        const want = values.map(v => "=" + String(v).replace("-", "−"));
        const found = [...document.querySelectorAll(".rhs .yu-text")].slice(-want.length);
        if (label.value !== "n = " + n || found.map(e => e.textContent).join() !== want.join())
            throw Error(name + " n = " + n + " expected " + want);
        if (document.documentElement.scrollWidth > innerWidth) throw Error("overflow at " + n);
        for (const path of document.querySelectorAll("[data-formula] use"))
            if (!document.getElementById(path.getAttribute("href").slice(1))) throw Error("missing glyph");
    }
    if (name === "fourth") {
        const marks = [...document.querySelectorAll("p .yu-keep > [data-formula] + span")];
        if (!marks.some(m => m.textContent === "、")) throw Error("ungrouped comma");
        for (const mark of marks) {
            const p = mark.closest("p"), svg = mark.previousElementSibling.querySelector("svg");
            const original = p.style.width;
            for (let w = 275; w <= 504; w += 3) {
                p.style.width = w + "px";
                const a = mark.getBoundingClientRect(), b = svg.getBoundingClientRect();
                if (Math.abs(a.top + a.height / 2 - b.top - b.height / 2) > 14)
                    throw Error("orphan " + mark.textContent + " at " + w);
            }
            p.style.width = original;
        }
    }
    return true;
}
