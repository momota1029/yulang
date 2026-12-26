async action => {
    const $ = selector => document.querySelector(selector);
    const [p, q] = document.querySelectorAll("[data-paper-input] input");
    const assert = (v, m) => { if (!v) throw Error(m + " " + $("[role=status]").textContent); };
    const settled = async () => {
        for (let i = 0; i < 800; i++) {
            if (!$("[data-paper-input]").hasAttribute("aria-busy")) return;
            await new Promise(r => setTimeout(r, 20));
        }
        throw Error("calculation timed out");
    };
    const set = (field, n) => {
        field.value = n;
        field.dispatchEvent(new Event("input", {bubbles:true}));
    };
    const check = (a,b,c) => {
        const found = [...document.querySelectorAll(".rhs .yu-text")].map(v=>v.textContent);
        const x = a < 0 ? "(−" + (-a) + ")" : String(a);
        assert(found[0].endsWith("=" + x + "/" + c) && found[1].endsWith("=" + b + "/" + c), found);
        const identity = Math.abs(a) + "²+" + b + "²=" + c + "²";
        assert([...document.querySelectorAll(".yu-text")].some(t=>t.textContent===identity), identity);
        // The paragraph is indented, the formula's internal line is not.
        // Otherwise the selection starts to the left of the drawn glyphs.
        const inline = [...document.querySelectorAll("p [data-formula]")];
        assert(inline.length > 0 && inline.every(f => {
            const text = f.querySelector(".yu-text").getBoundingClientRect();
            const svg = f.querySelector("svg").getBoundingClientRect();
            return Math.abs(text.left - svg.left) < .1 && Math.abs(text.right - svg.right) < .1;
        }), "inline math selection is offset");
        const chord = $('path[stroke="#b54e1e"]');
        const end = chord.getPointAtLength(chord.getTotalLength());
        assert(Math.abs(end.x - (8400 + 6500*a/c)) < 1.1 && Math.abs(end.y - (8100 - 6500*b/c)) < 1.1, chord.getAttribute("d"));
        assert(document.documentElement.scrollWidth <= innerWidth, "overflow");
        assert(!$("[data-source]"), "source");
        assert([...document.querySelectorAll("svg use")].every(v => document.getElementById(v.getAttribute("href").slice(1))), "bad glyph reference");
    };
    check(3,4,5);
    for (const [i,j] of [[2,1],[1,1],[5,12],[99,1],[1,99],[33,65],[2,1]]) {
        set(p, i);
        set(q, j);
        await settled();
        check(j*j-i*i,2*i*j,j*j+i*i);
        if (action === "change") return true;
    }
    set(q, 0);
    await settled();
    check(-3,4,5);
    assert($("[role=status]").textContent.includes("整数"),"zero denominator");
    $("[data-reset]").click();
    check(3,4,5);
    return true;
}
