async () => {
    const [d, k] = document.querySelectorAll("[data-bounded] input");
    const [width, height] = document.querySelectorAll("[data-bounded] output");
    const cells = () => [...document.querySelectorAll(".rhs[data-paper-slot]")];
    const move = (field, value) => {
        field.value = value;
        field.dispatchEvent(new Event("input", {bubbles: true}));
    };
    async function check(a, b) {
        const ready = () => +width.value === a && +height.value === b;
        for (let i = 0; i < 250 && !ready(); i++) await new Promise(done => setTimeout(done, 10));
        const layer = document.querySelector("g[data-paper-slot]");
        const labels = [...layer.querySelectorAll("text")].map(t => +t.textContent);
        const [area, perimeter] = cells().map(cell => cell.querySelector(".yu-text").textContent);
        if (!ready() || labels[0] !== a || labels[1] !== b ||
            layer.querySelectorAll("path").length !== a + b - 1 ||
            area !== "=dk=" + a*b || perimeter !== "=2(d+k)=" + 2*(a+b) ||
            document.documentElement.scrollWidth > innerWidth) throw Error("rectangle " + a + " x " + b);
    }
    await check(9, 4);
    const [sameArea, oldLength] = cells();
    document.querySelector("a[href='#d=6&k=6']").click();
    await check(6, 6);
    if (!sameArea.isConnected || oldLength.isConnected) throw Error("equal area");
    for (let a = 1; a <= 12; a++) {
        move(d, a);
        for (let b = 1; b <= 6; b++) {
            move(k, b);
            await check(a, b);
        }
    }
    return true;
}
