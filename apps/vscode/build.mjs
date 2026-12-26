import { build } from "esbuild";
import { execFileSync } from "node:child_process";
import { appendFileSync, copyFileSync, readFileSync, rmSync } from "node:fs";
import { join, resolve } from "node:path";
import { fileURLToPath } from "node:url";
import { stageFonts } from "../../web/playground/scripts/yumark-fonts.mjs";

process.chdir(fileURLToPath(new URL(".", import.meta.url)));
const root = resolve("../..");
const triple = process.env.CARGO_BUILD_TARGET || execFileSync("rustc", ["-vV"], {encoding:"utf8"}).match(/^host: (.+)$/m)[1];
const platform = triple.includes("-windows-") ? "win32" : triple.endsWith("-darwin") ? "darwin"
    : triple.endsWith("-linux-gnu") ? "linux" : null;
const arch = {x86_64: "x64", aarch64: "arm64"}[triple.split("-")[0]];
if (!platform || !arch) throw Error("Unsupported extension target " + triple);
const suffix = platform === "win32" ? ".exe" : "";
const target = resolve(root, process.env.CARGO_TARGET_DIR || "target");
const release = join(target, process.env.CARGO_BUILD_TARGET || "", "release");
// Build the server with the same core features as the release CLI.
// Rebuilding only yulang-lsp here would give it a different image version.
execFileSync("cargo", ["build","--locked","--release","-p","yu-core","-p","yulang-lsp","-p","yulang-dap",
    "--features","yu-core/syntax,yu-core/pdf","--example","yumark_canvas","--bin","yulang-lsp","--bin","yulang-dap"],
    {cwd:root,stdio:"inherit"});

rmSync("dist", {force:true,recursive:true});
const roman = stageFonts("dist/fonts");
// Native PDF output and the preview use the same optical sizes and slide
// faces as the portable CLI. Local builds can still use the base family.
if (process.env.YUMARK_BUNDLE_NATIVE_FONTS === "1") {
    const extra = readFileSync(join(root, "scripts/release/tex-fonts.txt"), "utf8");
    for (const name of extra.trim().split(/\r?\n/)) {
        copyFileSync(join(process.env.YUMARK_FONTS, name), join("dist/fonts", name));
    }
}
for (const file of ["yulang-lsp","yulang-dap","examples/yumark_canvas"]) {
    copyFileSync(join(release,file+suffix), join("dist",file.split("/").pop()+suffix));
}
await build({absWorkingDir:process.cwd(),entryPoints:["src/extension.mjs"],outfile:"dist/extension.cjs",platform:"node",
    bundle:true,external:["vscode"],target:"node18",format:"cjs"});
const editor = process.env.YUMARK_EDITOR_WASM || join(target,"vscode-editor");
if (!process.env.YUMARK_EDITOR_WASM) {
    execFileSync(process.execPath,["editor.mjs",editor],{stdio:"inherit"});
}
await build({absWorkingDir:process.cwd(),entryPoints:["media/panel.js"],outfile:"dist/panel.js",bundle:true,target:"es2022",
    alias:{"yumark-surface":join(editor,"yumark_editor_wasm.js"),"yumark-wasm":join(editor,"yumark_editor_wasm_bg.wasm")},
    define:{"import.meta.url":"undefined"},loader:{".wasm":"binary"}});
copyFileSync(join(root,"crates/yumark-editor/LICENSE-MIT"), "dist/yumark-editor-LICENSE.txt");
copyFileSync("media/panel.css","dist/panel.css");
for (const [i, face] of roman.entries()) {
    appendFileSync("dist/panel.css", '\n@font-face { font-family: YuRoman' + (3 + i)
        + '; src: url("./fonts/' + face + '.otf"); }\n');
}
if (process.argv.includes("--package")) {
    execFileSync(process.execPath,["node_modules/@vscode/vsce/vsce","package","--pre-release","--no-dependencies",
        "--target",platform+"-"+arch], {stdio:"inherit"});
}
