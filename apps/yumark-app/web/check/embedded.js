async () => {
    const bar = document.querySelector("[data-bounded]");
    const [d, k] = bar.querySelectorAll("input");
    const values = () => [...bar.querySelectorAll("output")].map(o => o.value).join();
    const busy = () => bar.hasAttribute("aria-busy");
    const change = (field, value) => {
        field.value = value;
        field.dispatchEvent(new Event("input", {bubbles: true}));
    };
    const wait = async condition => {
        for (let i = 0; i < 250 && !condition(); i++) await new Promise(done => setTimeout(done, 10));
        if (!condition()) throw Error("pending " + values() + " at " + d.value + "," + k.value);
    };
    const check = async (x, y) => {
        await wait(() => values() === x + "," + y);
        const [a, b] = document.querySelectorAll("g[data-paper-slot]");
        if (+k.max !== x || !a.textContent.endsWith("d = " + x) || !b.textContent.endsWith("k = " + y) || busy()) {
            throw Error("inconsistent " + values());
        }
    };
    await check(10, 4);
    change(d, 11);
    await check(11, 4);
    change(k, 5);
    await check(11, 5);
    change(d, 2);
    await check(2, 2);
    change(d, 10);
    change(k, 10);
    await check(10, 10);
    document.querySelector("a[href='#d=7&k=3']").click();
    await check(7, 3);
    const old = [...document.querySelectorAll("[data-paper-slot]")];
    // The sphere for 11 is already available, the cube for 8 is not.
    location.hash = "#d=11&k=8";
    await wait(busy);
    if (+d.value !== 11 || +k.value !== 8 || !old.every(node => node.isConnected)) {
        throw Error("mixed early and late results");
    }
    change(d, 6);
    await wait(busy);
    if (document.readyState !== "loading" || +k.value !== 6 || values() !== "7,3" ||
        !old.every(node => node.isConnected)) throw Error("partial replacement");
    // The first selection to finish after the response resumes is stale.
    document.querySelector("a[href='#d=16&k=6']").click();
    await check(16, 6);
    change(d, 13);
    await wait(busy);
    window.middlePaper = async () => {
        await check(13, 6);
        const cells = [...document.querySelectorAll("[data-paper-slot]")];
        location.hash = "#d=11&k=9";
        await wait(busy);
        if (values() !== "13,6" || !cells.every(node => node.isConnected)) {
            throw Error("incomplete change while waiting for the last part");
        }
        change(d, 5);
        await wait(busy);
        return document.readyState === "loading" && +k.value === 5;
    };
    window.finishPaper = async () => {
        await wait(() => document.readyState === "complete" && !document.querySelector("[data-paper-rest]"));
        await check(5, 5);
        change(d, 4);
        await Promise.resolve();
        if (values() !== "4,4" || busy()) throw Error("waited again for decoded data");
        change(d, 6);
        change(k, 6);
        await check(6, 6);
        location.hash = "";
        await check(10, 4);
        return true;
    };
    return document.readyState === "loading";
}
