if (typeof DecompressionStream === "undefined") return;
const bar = document.querySelector("[data-choices]");
const input = bar.querySelector("input");
const output = bar.querySelector("output");
const first = [...document.querySelectorAll("[data-choice-cell]")];
let current = first;
let selected = Number(input.defaultValue);
let loading;

async function unpack() {
    const bytes = Uint8Array.fromBase64
        ? Uint8Array.fromBase64(data)
        : Uint8Array.from(atob(data), c => c.charCodeAt(0));
    const stream = new Response(bytes).body.pipeThrough(new DecompressionStream("gzip"));
    return new Response(stream).json();
}

input.valueAsNumber = selected;
input.oninput = async () => {
    try {
        const [labels, pieces] = await (loading ??= unpack());
        // A drag can issue many events during the first decompression.
        const index = input.valueAsNumber;
        if (index === selected) return;
        let next = first;
        if (pieces[index] !== null) {
            const template = document.createElement("template");
            // Only the pre-rendered fragments from this document enter the
            // template. Labels and input values never become HTML.
            template.innerHTML = pieces[index];
            next = [...template.content.children];
        }
        current.forEach((cell, i) => cell.replaceWith(next[i]));
        output.value = labels[index];
        input.setAttribute("aria-valuetext", labels[index]);
        current = next;
        selected = index;
    } catch {
        // Keep the last complete typeset page readable.
        bar.hidden = true;
    }
};
bar.hidden = false;
