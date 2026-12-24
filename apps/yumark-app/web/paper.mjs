// node paper.mjs [--slider INITIAL] ARTICLE.yu OUTPUT.html ["n = 2" "n = 10" ...]
// Render each choice with the normal Yumark compositor, including the first.
import {execFileSync} from "node:child_process";
import {mkdirSync, mkdtempSync, readFileSync, renameSync, rmSync, writeFileSync} from "node:fs";
import {dirname, join, resolve} from "node:path";
import {fileURLToPath} from "node:url";
import {compose} from "./paper/compose.mjs";

const root = fileURLToPath(new URL("../../../", import.meta.url));
const target = process.env.CARGO_TARGET_DIR || join(root, "target");
const bin = process.platform === "win32" ? "math_pdf.exe" : "math_pdf";
const renderer = resolve(process.env.MATH_PDF || join(target, "release/examples", bin));

function build(source, output, choices, initial) {
    const work = mkdtempSync(join(dirname(output), ".yumark-paper-"));
    try {
        const env = {...process.env};
        if (env.YUMARK_FONTS) env.YUMARK_FONTS = resolve(env.YUMARK_FONTS);
        const documents = (choices.length ? choices : [null]).map((choice, i) => {
            // Values are data. Never interpolate them into the manuscript.
            const cwd = join(work, String(i));
            mkdirSync(cwd);
            if (choice !== null) writeFileSync(join(cwd, "yumark-choice.txt"), choice);
            const page = join(cwd, "article.html");
            execFileSync(renderer, ["--html", source, page], {cwd, env, stdio: "inherit"});
            return readFileSync(page, "utf8");
        });
        const content = compose(documents, choices, initial);
        const page = join(work, "publish");
        writeFileSync(page, content);
        renameSync(page, output);
        console.log(output, Buffer.byteLength(content), "bytes");
    } finally {
        rmSync(work, {recursive: true, force: true});
    }
}

const args = process.argv.slice(2);
const initial = args[0] === "--slider" ? args.splice(0, 2)[1] : null;
const [source, output, ...choices] = args;
if (!source || !output?.endsWith(".html") || resolve(source) === resolve(output)
        || initial !== null && (choices.length < 2 || !choices.includes(initial))
        || choices.some(s => !s.trim()) || new Set(choices).size !== choices.length) {
    console.error('usage: node paper.mjs [--slider INITIAL] ARTICLE.yu OUTPUT.html ["n = 2" "n = 10" ...]');
    process.exitCode = 2;
} else {
    try {
        build(resolve(source), resolve(output), choices, initial);
    } catch (e) {
        console.error("yumark-app:", e.code === "ENOENT" && e.path === renderer
            ? "Build math_pdf with syntax,pdf or specify MATH_PDF." : e.message);
        process.exitCode = 1;
    }
}
