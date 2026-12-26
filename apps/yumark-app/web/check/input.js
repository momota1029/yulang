async action => {
    const $ = s => document.querySelector(s);
    const panel = $("[data-paper-input]");
    const log = $("textarea");
    const limit = $("input");
    const failure = () => $("[role=status]").textContent;
    const assert = (v, msg) => { if (!v) throw Error(msg + " " + failure()); };
    const pause = ms => new Promise(r => setTimeout(r, ms));
    const until = async (f, msg) => {
        for (let i = 0; i < 800; i++) {
            if (f()) return;
            if (!$("[data-retry]").hidden) break;
            await pause(20);
        }
        throw Error(msg + ": " + failure());
    };
    const result = () => [...document.querySelectorAll(".rhs .yu-text")].map(e => e.textContent).join(",");
    const check = (ratio, total) => {
        assert(result() === "=" + ratio + ",=" + total, result());
        assert([...document.querySelectorAll("mfrac mn")].map(e => e.textContent).join("/") === ratio, "MathML");
        for (const el of document.querySelectorAll("[data-formula] use"))
            assert(document.getElementById(el.getAttribute("href").slice(1)), "missing glyph");
        const ids = [...document.querySelectorAll("[id]")].map(n => n.id);
        assert(ids.length === new Set(ids).size, "duplicate identifier");
        assert(!$("[data-source],[data-file]"), "source ranges leaked");
        assert(document.documentElement.scrollWidth <= innerWidth, "horizontal overflow");
        assert(window.fixedCell === $("[data-formula]"), "static formula replaced");
    };
    const edit = (field, value) => {
        field.value = value;
        field.dispatchEvent(new Event("input", {bubbles:true}));
    };
    const settled = () => until(() => !panel.hasAttribute("aria-busy"), "render");
    if (action === "preset") {
        window.fixedCell = $("[data-formula]");
        edit(limit,"4");
        await pause(160);
        check("2/3",113);
        for (const t of ["42","50","42"]) {
            edit(limit,t);
            await settled();
            check("1/3",72);
        }
        return true;
    }
    if (action === "mixed") {
        const calls = [];
        const original = Worker.prototype.postMessage;
        let delay = false, release;
        Worker.prototype.postMessage = function(packet, ...rest) {
            if (Array.isArray(packet) && (packet[0] == null || packet[0].length < 20)) {
                calls.push(packet);
                if (delay) {
                    const receive = this.onmessage;
                    this.onmessage = e => {
                        this.onmessage = receive;
                        release = () => receive.call(this,e);
                    };
                }
            }
            return original.call(this,packet,...rest);
        };
        // 42 only has a preset for the original log. Editing even a
        // single digit must use the worker and include the local limit.
        edit(log, log.value.replace("41 ms","43 ms"));
        await settled();
        check("2/3",115);
        assert(calls.length === 1 && calls[0][0].trim() === "42" && calls[0][1].includes("43 ms"), "partial preset key");
        // Hold the response for this draft while a local result wins.
        delay = true;
        edit(limit,"79");
        await until(() => release, "held reply");
        edit(log,log.defaultValue);
        edit(limit,"50");
        await settled();
        check("1/3",72);
        assert(calls.length === 2, "preset contacted worker");
        release();
        delay = false;
        check("1/3",72);
        // The worker still holds 79 and the edited log. Omit values
        // only relative to that draft, even after showing the preset.
        edit(limit,"40");
        await settled();
        check("2/3",113);
        assert(calls.length === 3 && calls[2][1].includes("41 ms"), "worker draft advanced locally");
        Worker.prototype.postMessage = original;
        return true;
    }
    if (action === "retry") {
        window.fixedCell = $("[data-formula]");
        edit(log, log.value.trimEnd() + "\nGET /api/猫 took 68 ms");
        edit(limit, "50");
        await until(() => !$("[data-retry]").hidden, "download failure");
        assert(failure() && limit.value === "50", "lost draft");
        check("2/3",113);
        $("[data-retry]").click();
        await settled();
        check("2/4",140);
        assert($("[data-retry]").hidden && !failure(), "retry did not recover");
        return true;
    }
    if (action !== "recover") {
        const calls = [];
        const post = Worker.prototype.postMessage;
        Worker.prototype.postMessage = function(packet, ...rest) {
            if (Array.isArray(packet) && (packet[0] == null || packet[0].length < 20)) calls.push(packet);
            return post.call(this, packet, ...rest);
        };
        window.fixedCell = $("[data-formula]");
        assert(!panel.hidden && limit.value === "41", "initial inputs");
        check("2/3", 113);
        limit.focus();
        limit.dispatchEvent(new Event("compositionstart", {bubbles:true}));
        edit(limit, "42");
        await pause(130);
        check("2/3", 113);
        limit.dispatchEvent(new Event("compositionend", {bubbles:true}));
        await settled();
        check("1/3", 72);
        assert(document.activeElement === limit, "focus lost");
        assert(calls.length === 1 && calls[0][0].trim() === "42" && calls[0][1] === null,
            "unchanged log crossed worker boundary");
        Worker.prototype.postMessage = post;
        if (action === "first") return true;
        edit(log, log.value.trimEnd() + "\nGET /api/猫 took 68 ms");
        edit(limit, "50");
        await settled();
        check("2/4", 140);
        assert([...document.querySelectorAll("svg text")].some(t => t.textContent === "猫"), "chart");
        if (action === "change") return true;
    }
    // Rejection keeps the previous cells and local draft. Recovery does
    // not need another download, even after changing several fields.
    edit(limit, "-1");
    await settled();
    assert(failure().includes("整数") && limit.value === "-1", "missing input error");
    check("2/4", 140);
    edit(limit, "761");
    await settled();
    assert(!failure(), "error persists");
    check("0/4", 0);
    edit(log, "GET /api/a took 7 ms\n".repeat(11) + "GET /api/b took 9732 ms");
    await settled();
    check("1/12", 9732);
    edit(log, "<img src=x onerror=alert(1)>\nGET /api/<img> took 7 ms");
    edit(limit, "7");
    await settled();
    check("1/1", 7);
    assert(!$("img") && [...document.querySelectorAll("svg text")].some(el => el.textContent === "<img>"), "data became markup");
    edit(log, "GET /api/v2/x-7 took 70 ms\nGET /api/ took 8 ms\nGET /api/a b took 9 ms");
    await settled();
    check("1/1", 70);
    assert([...document.querySelectorAll("svg text")].some(el => el.textContent === "v2/x-7"), "path");
    edit(log, log.defaultValue);
    edit(limit, "42");
    await settled();
    check("1/3", 72);
    assert($("[data-paper-cell] svg") && ![...document.querySelectorAll("svg text")].some(t => t.textContent === "猫"), "chart not restored");
    $("[data-reset]").click();
    assert(limit.value === "41" && $("[data-reset]").hidden, "reset");
    check("2/3", 113);
    const drop = file => {
        const event = new Event("drop", {bubbles:true, cancelable:true});
        Object.defineProperty(event,"dataTransfer",{value:{files:[file]}});
        log.dispatchEvent(event);
        assert(event.defaultPrevented,"drop");
    };
    // All changes remain local. Retain the original split scripts, even on
    // UTF-8 failures. File requests may settle out of order.
    const valid = new File(["GET /api/猫 took 90 ms\r\nGET /api/a took 8 ms"],"log.txt");
    drop(valid);
    await settled();
    check("1/2",90);
    drop(new File([new Uint8Array([0x80])],"invalid.txt"));
    await settled();
    assert(failure().includes("UTF-8") && log.value.includes("猫"),"bad file");
    check("1/2",90);
    let release;
    const late = {arrayBuffer: () => new Promise(r => { release = r; })};
    drop(late);
    edit(log, "GET /api/b took 57 ms");
    release(await valid.arrayBuffer());
    await settled();
    check("1/1",57);
    assert(log.value.endsWith("57 ms"), "late file replaced typing");
    drop(late);
    drop(valid);
    await settled();
    release(new TextEncoder().encode("GET /api/b took 57 ms"));
    await pause(100);
    check("1/2",90);
    drop(late);
    $("[data-reset]").click();
    release(await valid.arrayBuffer());
    await pause(100);
    assert(log.value===log.defaultValue.replace(/\r\n?/g,"\n"),"late file after reset");
    check("2/3",113);
    return true;
}
