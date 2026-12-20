import { build } from "esbuild";
import { execFileSync } from "node:child_process";
import { copyFileSync, mkdirSync, rmSync } from "node:fs";
import { join, resolve } from "node:path";
import { fileURLToPath } from "node:url";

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
for (const args of [["-p","yu-core","--features","syntax,pdf","--example","yumark_canvas"],["-p","yulang-lsp"]]) {
    execFileSync("cargo", ["build","--locked","--release",...args], {cwd:root,stdio:"inherit"});
}

rmSync("dist", {force:true,recursive:true});
mkdirSync("dist/fonts", {recursive:true});
for (const name of ["latinmodern-math.otf","HaranoAjiMincho-Regular.otf","HaranoAjiGothic-Medium.otf"]) {
    const path = process.env.YUMARK_FONTS ? join(process.env.YUMARK_FONTS,name)
        : execFileSync("kpsewhich", [name], {encoding:"utf8"}).trim();
    copyFileSync(path, join("dist/fonts",name));
}
for (const license of ["LatinModernMath-LICENSE.txt","HaranoAji-LICENSE.txt"]) {
    copyFileSync(join(root,"web/playground/fonts", license), join("dist/fonts",license));
}
for (const file of ["yulang-lsp","examples/yumark_canvas"]) {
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
if (process.argv.includes("--package")) {
    execFileSync(process.execPath,["node_modules/@vscode/vsce/vsce","package","--pre-release","--no-dependencies",
        "--target",platform+"-"+arch], {stdio:"inherit"});
}
