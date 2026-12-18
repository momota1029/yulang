// Pack the local demo for file://. Keep fonts, sources and generated Wasm in
// the build directory, outside the site bundle and outside version control.
import {readFileSync, readdirSync, writeFileSync} from "node:fs";
import {join} from "node:path";

const dir = process.argv[2];
const read = (file, encoding = "utf8") => readFileSync(join(dir, file), encoding);
const assets = {
    "./paper.js": "text/javascript", "preview.js": "text/javascript",
    "./yumark_preview.js": "text/javascript", "yumark_preview_bg.wasm": "application/wasm",
    "HaranoAjiMincho-Regular.otf": "font/otf", "HaranoAjiGothic-Medium.otf": "font/otf",
    "STIXTwoMath-Regular.otf": "font/otf",
};
for (const file of readdirSync("examples/yumark_article")) {
    if (file.endsWith(".yu")) assets[file] = "text/plain";
}
const payload = Object.entries(assets).map(([name, type]) => [name, type, read(name, "base64")]);

function openPreview(files, css, worker) {
    const urls = globalThis.yumarkFiles = {};
    const blobs = globalThis.yumarkBlobs = {};
    for (const [name, type, b64] of files) {
        const raw = atob(b64);
        const bytes = new Uint8Array(raw.length);
        for (let i = 0; i < raw.length; i++) bytes[i] = raw.charCodeAt(i);
        blobs[name] = new Blob([bytes], {type});
        urls[name] = URL.createObjectURL(blobs[name]);
    }
    const style = document.createElement("style");
    style.textContent = css.replace("HaranoAjiGothic-Medium.otf", urls["HaranoAjiGothic-Medium.otf"]);
    document.head.append(style);
    urls["./worker.js"] = URL.createObjectURL(new Blob([worker], {type:"text/javascript"}));
    import(urls["preview.js"]);
}

const args = JSON.stringify([payload, read("preview.css"), read("worker.js")]).replaceAll("<", "\\u003c");
const html = read("index.html")
    .replace('<link rel="stylesheet" href="preview.css">', "")
    .replace('<script type="module" src="preview.js"></script>',
        () => "<script>(" + openPreview.toString() + ")(..." + args + ")</script>");
writeFileSync(dir + ".html", html);
