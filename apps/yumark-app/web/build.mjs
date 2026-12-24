// node apps/yumark-app/web/build.mjs [--precompute | --standalone] APP.yu OUTPUT.html
import {execFileSync} from "node:child_process";
import {createHash} from "node:crypto";
import {existsSync, mkdtempSync, readFileSync, renameSync, rmSync, writeFileSync} from "node:fs";
import {basename, dirname, join, resolve} from "node:path";
import {fileURLToPath} from "node:url";
import {gzipSync} from "node:zlib";
import {escape, render} from "./render.mjs";
import {prepare, splitCode} from "./wasm.mjs";

const here = dirname(fileURLToPath(import.meta.url));
const root = resolve(here, "../../..");
const asset = name => readFileSync(join(here, name), "utf8");

async function build(input, output, mode) {
    if (!existsSync(input)) throw Error("Cannot read " + input);
    const tmp = mkdtempSync(join(dirname(output), ".yumark-"));
    try {
        const title = escape(basename(input, ".yu"));
        if (mode === "--precompute") {
            const pages = JSON.parse(execFileSync("cargo", ["run", "--quiet", "--locked", "--release",
                "-p", "yumark-app", "--", "precompute", input],
                {cwd: root, stdio: ["ignore", "pipe", "inherit"], maxBuffer: 16 << 20}));
            const [first, ...rest] = pages.map(render);
            const templates = rest.map(page => "<template>" + page + "</template>").join("");
            publish(tmp, output, html(title, first, templates, asset("pages.js")));
        } else {
            const {initial, worker, wasm} = await prepare(root, input, tmp);
            const first = render(initial);
            const pack = bytes => gzipSync(bytes, {level: 9}).toString("base64");
            let loader;
            if (mode === "--standalone") {
                const data = JSON.stringify([worker, [pack(wasm)]]).replaceAll("<", "\\u003c");
                loader = "function loadRuntime() { boot(..." + data + "); }";
            } else {
                // A cached page must always get its own checked program.
                // Publish both parts before switching the HTML.
                const [head, code, tail] = splitCode(wasm);
                const part = (name, data) => {
                    const script = "document.currentScript.payload = " + JSON.stringify(data) + ";";
                    const hash = createHash("sha256").update(script).digest("hex").slice(0, 24);
                    const path = "yumark-" + name + "-" + hash + ".js";
                    publish(tmp, join(dirname(output), path), script);
                    return path;
                };
                const paths = [part("code", pack(code)), part("app", [worker, pack(head), pack(tail)])];
                loader = "const runtimeParts = " + JSON.stringify(paths) + ";\n" + asset("loader.js");
            }
            const host = asset("screen.js") + "\n" + loader;
            publish(tmp, output, html(title, first, "", host, initial.revision));
        }
    } finally {
        rmSync(tmp, {recursive: true, force: true});
    }
}

function publish(tmp, output, content) {
    const staged = join(tmp, "publish");
    writeFileSync(staged, content);
    renameSync(staged, output);
    console.log(output, Buffer.byteLength(content), "bytes");
}

function html(title, first, templates, host, revision) {
    const state = revision === undefined ? 'aria-live="polite"' : 'data-revision="' + revision + '"';
    return [
        "<!doctype html><html lang=ja><meta charset=utf-8>",
        '<meta name="viewport" content="width=device-width,initial-scale=1">',
        "<title>", title, "</title><style>", asset("screen.css"), "</style>",
        "<noscript><style>body{padding-bottom:0}button{display:none}.inbox::before{content:attr(data-title)}</style></noscript>",
        "<body><header><h1>", title, '</h1><span role="status"></span></header>',
        '<aside hidden><span role="alert"></span><button id="discard" hidden>入力を戻す</button></aside>',
        '<main><nav aria-label="Inbox" hidden></nav><div id="screen" tabindex="-1" ', state, ">",
        first, "</div></main>", templates,
        "<script>", asset("layout.js"), "\n", host, "</script></body></html>",
    ].join("");
}

const args = process.argv.slice(2);
const mode = args[0]?.startsWith("--") ? args.shift() : "";
const [input, output, ...rest] = args;
if (!["", "--standalone", "--precompute"].includes(mode) ||
        !input || !output?.endsWith(".html") || rest.length || resolve(input) === resolve(output)) {
    console.error("usage: node apps/yumark-app/web/build.mjs [--precompute | --standalone] APP.yu OUTPUT.html");
    process.exitCode = 2;
} else {
    try {
        await build(resolve(input), resolve(output), mode);
    } catch (e) {
        console.error("yumark-app:", e.code === "ENOENT" && e.path === "wasm-bindgen"
            ? "Install wasm-bindgen-cli 0.2.130 to build browser apps." : e.message ?? e);
        process.exitCode = 1;
    }
}
