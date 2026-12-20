// Build the same small editing surface used by the Playground. Release jobs
// share this portable output across all four native extension hosts.
import {execFileSync} from "node:child_process";
import {resolve,join} from "node:path";
import {fileURLToPath} from "node:url";

const cwd = fileURLToPath(new URL("../..", import.meta.url));
const out = resolve(process.argv[2]);
const target = resolve(cwd,process.env.CARGO_TARGET_DIR || "target");
execFileSync("cargo", ["build","--release","--locked","--target","wasm32-unknown-unknown","-p","yumark-editor-wasm"],
    {cwd,stdio:"inherit"});
execFileSync("wasm-bindgen",["--target","web","--remove-name-section","--out-dir",out,
    join(target,"wasm32-unknown-unknown/release/yumark_editor_wasm.wasm")],{cwd,stdio:"inherit"});
