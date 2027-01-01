// Pack the local demo for file://. Keep fonts, sources and generated Wasm in
// the build directory, outside the site bundle and outside version control.
import {existsSync, readFileSync, readdirSync, writeFileSync} from "node:fs";
import {join} from "node:path";
import {gzipSync} from "node:zlib";
import {romanFaces, scriptFace, scriptLicense} from "./yumark-fonts.mjs";

const dir = process.argv[2];
const read = (file, encoding = "utf8") => readFileSync(join(dir, file), encoding);
const assets = {
    "yumark_preview_bg.wasm": "application/wasm",
    "./roman-fonts.js": "text/javascript", "LatinModern-LICENSE.txt": "text/plain",
    "HaranoAji-LICENSE.txt": "text/plain", "LatinModernMath-LICENSE.txt": "text/plain",
    "./slides.js": "text/javascript", "./paper-motion.js": "text/javascript",
    "./paper-draft.js": "text/javascript", "yumark-editor-LICENSE.txt": "text/plain",
    "./yumark_editor_wasm.js": "text/javascript", "yumark_editor_wasm_bg.wasm": "application/wasm",
    "./paper-edit.js": "text/javascript", "./paper.js": "text/javascript", "preview.js": "text/javascript",
    "./colors.js": "text/javascript",
    "./display.js": "text/javascript", "./archive.js": "text/javascript", "./inspect.js": "text/javascript",
    "./yumark_preview.js": "text/javascript", "./worker.js": "text/javascript",
    "HaranoAjiMincho-Regular.otf": "font/otf", "HaranoAjiGothic-Medium.otf": "font/otf",
    "latinmodern-math.otf": "font/otf",
};
if (romanFaces.every(face => existsSync(join(dir, face + ".otf")))) {
    for (const face of romanFaces) assets[face + ".otf"] = "font/otf";
}
if (existsSync(join(dir, scriptFace + ".otf"))) {
    assets[scriptFace + ".otf"] = "font/otf";
    assets[scriptLicense] = "text/plain";
}
for (const file of readdirSync(new URL("../../../examples/yumark_article/", import.meta.url))) {
    if (file.endsWith(".yu")) assets[file] = assets["en/" + file] = "text/plain";
}
// Hand each asset to the browser as it arrives. In particular, the
// compiler can start while the HTML parser is still reading the fonts.
function loader() {
    const urls = globalThis.yumarkFiles = {};
    const blobs = globalThis.yumarkBlobs = {};
    const jobs = [];
    let writer, failure;
    // A stream can fail before the parser reaches open().
    const failed = e => { failure ??= e; };

    function bytes(b64) {
        if (Uint8Array.fromBase64) return Uint8Array.fromBase64(b64);
        const raw = atob(b64);
        const data = new Uint8Array(raw.length);
        for (let i = 0; i < raw.length; i++) data[i] = raw.charCodeAt(i);
        return data;
    }

    function store(name, blob) {
        blobs[name] = blob;
        urls[name] = URL.createObjectURL(blob);
    }

    async function unpack(name, type, stream) {
        // A fresh worker can instantiate the same immutable module after a stop.
        if (type === "application/wasm" && WebAssembly.compileStreaming) {
            blobs[name] = await WebAssembly.compileStreaming(
                new Response(stream, {headers: {"Content-Type": type}}));
        } else {
            const decoded = await new Response(stream).blob();
            store(name, decoded.slice(0, decoded.size, type));
        }
    }

    return {
        add(name, type, gzip, last) {
            const data = document.currentScript.previousElementSibling;
            try {
                if (failure) return;
                const part = bytes(data.content.textContent);
                if (!gzip) return store(name, new Blob([part], {type}));
                // Parts of one asset are contiguous. Write in parser order
                // while the browser reads the rest of the standalone file.
                if (!writer) {
                    const {readable, writable} = new DecompressionStream("gzip");
                    writer = writable.getWriter();
                    jobs.push(unpack(name, type, readable).catch(failed));
                }
                jobs.push(writer.write(part).catch(failed));
                if (last) {
                    jobs.push(writer.close().catch(failed));
                    writer = undefined;
                }
            } catch (e) {
                failed(e);
            } finally {
                data.remove();
            }
        },
        async open() {
            if (writer) {
                const error = failure ?? Error("Incomplete preview asset");
                writer.abort(error).catch(failed);
                throw error;
            }
            await Promise.all(jobs);
            if (failure) throw failure;
            await import(urls["preview.js"]);
        },
    };
}

const scripts = ["<script>const previewAssets = (" + loader.toString() + ")();</script>"];
// Limit each text node to 512 KiB of base64. Uncompressed assets fit
// in one part. Even an empty source file must install a blob.
const partSize = 384 * 1024;
for (const [name, type] of Object.entries(assets)) {
    const bytes = read(name, null);
    const gzip = bytes.length >= 65536;
    const packed = gzip ? gzipSync(bytes, {level: 9}) : bytes;
    for (let pos = 0; pos < packed.length || pos === 0; pos += partSize) {
        const part = packed.subarray(pos, pos + partSize);
        const last = pos + part.length === packed.length;
        const args = JSON.stringify([name, type, gzip, last]).replaceAll("<", "\\u003c");
        scripts.push("<template>" + part.toString("base64") + "</template>",
            "<script>previewAssets.add(..." + args + ");</script>");
    }
}
scripts.push(`<script>previewAssets.open().catch(e => {
    document.getElementById("state").textContent = "起動エラー";
    document.getElementById("empty").textContent = String(e);
});</script>`);

const html = read("index.html")
    .replace(/<link rel="stylesheet" href="(editor|preview)\.css">/g,
        (_, name) => "<style>" + read(name + ".css") + "</style>")
    .replace('<script type="module" src="preview.js"></script>', () => scripts.join("\n"));
writeFileSync(dir + ".html", html);
