// Check the document, its changing SVG layers and the selectable math
// together. In particular, do not wait for the first unpack before dragging.
async () => {
    const panel = document.querySelector("[data-bounded]");
    const [dimension, terms] = panel.querySelectorAll("input");
    const [dOut, kOut] = panel.querySelectorAll("output");
    const find = selector => [...document.querySelectorAll(selector)];
    const layers = () => find("g[data-paper-slot]");
    const equations = () => find(".rhs[data-paper-slot]");
    const axis = layers()[0].parentNode.querySelector("path");
    const move = (field, n) => {
        field.value = n;
        field.dispatchEvent(new Event("input", {bubbles: true}));
    };
    const wait = async predicate => {
        for (let i = 0; i < 250 && !predicate(); i++) {
            await new Promise(done => setTimeout(done, 10));
        }
        if (!predicate()) throw Error("timeout at " + dimension.value + "," + terms.value);
    };
    const gcd = (a, b) => b ? gcd(b, a % b) : a;
    const ratio = (a, b) => {
        const g = gcd(a, b);
        return String(a / g) + (b === g ? "" : "/" + b / g);
    };
    async function check(d, k) {
        await wait(() => +dOut.value === d && +kOut.value === k);
        const [sphere, cube] = layers();
        const [a, b] = equations().map(cell => cell.querySelector(".yu-text").textContent);
        if (panel.hidden || +terms.max !== d || +dimension.value !== d || +terms.value !== k ||
            !axis.isConnected || document.querySelector("[data-source]") ||
            !sphere.textContent.endsWith("d = " + d) || !cube.textContent.endsWith("k = " + k) ||
            a !== "=" + ratio(3*d, d+2) + ", E[A⁶]=" + ratio(15*d*d, (d+2)*(d+4)) ||
            b !== "=" + ratio(3*k-2, k) + ", E[B⁶]=" + ratio(15*k*k-30*k+16, k*k) ||
            document.documentElement.scrollWidth > innerWidth) {
            throw Error("inconsistent d=" + d + " k=" + k + " " + a + " " + b);
        }
    }
    await check(10, 4);
    move(dimension, 16);
    move(terms, 15);
    move(dimension, 2);
    location.hash = "#p3";
    await check(2, 2);
    await new Promise(done => setTimeout(done, 200));
    if (location.hash !== "#p3") throw Error("overwrote an article anchor");
    const cube = layers()[1], cubeEq = equations()[1];
    move(dimension, 7);
    await check(7, 2);
    if (!cube.isConnected || !cubeEq.isConnected) throw Error("replaced cube");
    for (let d = 2; d <= 16; d++) {
        move(dimension, d);
        await check(d, +terms.value);
        const sphere = layers()[0], sphereEq = equations()[0];
        for (let k = 1; k <= d; k++) {
            move(terms, k);
            await check(d, k);
            if (!sphere.isConnected || !sphereEq.isConnected) throw Error("replaced sphere");
        }
    }
    await wait(() => location.hash === "#d=16&k=16");
    document.querySelector("a[href='#d=7&k=3']").click();
    await check(7, 3);
    location.hash = "#d=4&k=9";
    await check(4, 4);
    history.back();
    await check(7, 3);
    location.hash = "";
    await check(10, 4);
    return true;
}
