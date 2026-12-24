// Prepare the checked program and initial frame without JS imports.
// Wizer snapshots linear memory. Consider even comments in the input public.
import {execFileSync} from "node:child_process";
import {existsSync, readFileSync, writeFileSync} from "node:fs";
import {homedir} from "node:os";
import {join} from "node:path";

export async function prepare(root, input, tmp) {
    const target = "wasm32-unknown-unknown";
    const wizer = join(root, "web/playground/node_modules/@bytecodealliance/wizer/wizer.js");
    if (!process.env.WIZER && !existsSync(wizer)) {
        throw Error("Set WIZER or run npm ci --prefix web/playground to install Wizer.");
    }
    const version = execFileSync("wasm-bindgen", ["--version"], {encoding: "utf8"}).trim();
    if (version !== "wasm-bindgen 0.2.130") throw Error("Expected wasm-bindgen 0.2.130, found " + version);
    const env = {...process.env};
    // File names in dependency diagnostics can contain the builder's home.
    const flags = env.CARGO_ENCODED_RUSTFLAGS?.split("\x1f")
        ?? env.RUSTFLAGS?.split(/\s+/) ?? [];
    env.CARGO_ENCODED_RUSTFLAGS = [...flags.filter(Boolean),
        "--remap-path-prefix=" + homedir() + "=/home",
        "--remap-path-prefix=" + root + "=/yulang"].join("\x1f");
    // The linked binary is the same for all apps. Source bytes enter
    // only through Wizer, so editing a .yu file requires no Rust rebuild.
    const build = execFileSync("cargo", ["rustc", "--locked", "--release", "--target", target,
        "--message-format=json-render-diagnostics", "-p", "yumark-app", "--example", "yumark_web",
        "--", "-C", "link-arg=-z", "-C", "link-arg=stack-size=16777216"],
        {cwd: root, env, stdio: ["ignore", "pipe", "inherit"], encoding: "utf8"});
    const raw = build.trim().split("\n").map(line => JSON.parse(line))
        .find(m => m.reason === "compiler-artifact" && m.target.name === "yumark_web")
        ?.filenames.find(path => path.endsWith(".wasm"));
    if (!raw) throw Error("Cargo did not report a Yumark Wasm artifact.");
    const sourceModule = join(tmp, "input.wat");
    const bytes = readFileSync(input);
    // WAT hex escapes are byte-oriented, including quotes and newlines.
    const hex = bytes.toString("hex").replace(/../g, "\\$&");
    writeFileSync(sourceModule, `(module
        (memory ${Math.ceil(bytes.length / 65536)})
        (data (i32.const 0) "${hex}")
        (func (export "input_len") (result i32) i32.const ${bytes.length})
        (func (export "input_byte") (param i32) (result i32) local.get 0 i32.load8_u))`);
    const prepared = join(tmp, "prepared.wasm");
    const args = ["--preload", "yumark=" + sourceModule, "-f", "wizer.initialize", "-o", prepared, raw];
    if (process.env.WIZER) execFileSync(process.env.WIZER, args, {stdio: "inherit"});
    else execFileSync(process.execPath, [wizer, ...args], {stdio: "inherit"});
    execFileSync("wasm-bindgen", ["--target", "web", "--no-typescript",
        "--remove-name-section", "--out-name", "app", "--out-dir", tmp, prepared], {stdio: "inherit"});

    const module = "data:text/javascript;base64," + readFileSync(join(tmp, "app.js")).toString("base64");
    const wasm = readFileSync(join(tmp, "app_bg.wasm"));
    const app = await import(module);
    await app.default({module_or_path: wasm});
    const initial = JSON.parse(app.screen());
    const worker = "const runtime = " + JSON.stringify(module) + ";\n" + readFileSync(new URL("worker.js", import.meta.url), "utf8");
    return {initial, worker, wasm};
}

// Walk sections of the already validated Wasm module. Keep every byte
// (including the size field) and only split at the code section.
export function splitCode(wasm) {
    for (let start = 8; start < wasm.length;) {
        let pos = start;
        const id = wasm[pos++];
        let size = 0;
        for (let factor = 1; ; factor *= 128) {
            const byte = wasm[pos++];
            size += (byte & 127) * factor;
            if (!(byte & 128)) break;
        }
        if (id === 10) {
            return [wasm.subarray(0, start), wasm.subarray(start, pos + size), wasm.subarray(pos + size)];
        }
        start = pos + size;
    }
    throw Error("Missing Wasm code section");
}
