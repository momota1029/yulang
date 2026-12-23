import { spawn } from "node:child_process";
import { join } from "node:path";

export const executable = (dir, name) => join(dir, name + (process.platform === "win32" ? ".exe" : ""));
const symbols = ""; // Use the engine’s standard math repertoire.

// Ordered request/reply stream. Only the export reply switches to binary,
// for exactly the byte count advertised by its JSON header.
export function startEngine(dir, entry, onExit) {
    const child = spawn(executable(dir,"yumark_canvas"), [entry, join(dir,"fonts"),symbols],
        {cwd:dir,windowsHide:true,stdio:"pipe"});
    const pending = [];
    let failure, logs = "", timer;
    const stop = (reason, notify = true) => {
        if (failure) return;
        failure = reason;
        clearTimeout(timer);
        child.kill();
        for (const call of pending.splice(0)) call.reject(reason);
        if (notify) onExit(reason.message);
    };
    const watch = () => {
        clearTimeout(timer);
        if (pending.length) timer = setTimeout(() => stop(Error("Yumark timed out")), pending[0].timeout);
    };
    child.stderr.setEncoding("utf8").on("data", data => logs = (logs + data).slice(-1600));
    child.on("error", e => stop(e));
    child.stdin.on("error", e => stop(e));
    child.on("close", () => stop(Error(logs || "Yumark stopped")));
    receive().catch(e => stop(e));
    async function receive() {
        let bytes = 0, pieces = [];
        for await (let chunk of child.stdout) {
            while (chunk.length) {
                if (bytes) {
                    const n = Math.min(bytes, chunk.length);
                    pieces.push(chunk.subarray(0,n));
                    chunk = chunk.subarray(n);
                    bytes -= n;
                    if (!bytes) {
                        pending.shift().resolve(Buffer.concat(pieces));
                        pieces = [];
                        watch();
                    }
                    continue;
                }
                const end = chunk.indexOf(10);
                if (end < 0) { pieces.push(chunk); break; }
                pieces.push(chunk.subarray(0,end));
                const result = JSON.parse(Buffer.concat(pieces).toString("utf8"));
                chunk = chunk.subarray(end + 1);
                pieces = [];
                if (result.bytes) bytes = result.bytes;
                else {
                    pending.shift().resolve(result);
                    watch();
                }
            }
        }
    }
    return {
        request(data) {
            if (failure) return Promise.reject(failure);
            return new Promise((resolve,reject) => {
                // Book-sized manuscripts and PDF figures can legitimately
                // take longer than a view or cursor request.
                const timeout = ["build","pdf","pdf_with_images"].includes(data.op) ? 180000 : 30000;
                pending.push({resolve,reject,timeout});
                if (pending.length === 1) watch();
                child.stdin.write(JSON.stringify(data) + "\n");
            });
        },
        dispose() { stop(Error("Preview closed"), false); }
    };
}

// Source maps use UTF-8 byte ranges. The compiler and VS Code share the
// same LF-normalized text, including unsaved edits in other documents.
export const normalize = text => text.replace(/^\uFEFF/u, "").replace(/\r\n?/g, "\n");
export function position(text, offset) {
    const prefix = Buffer.from(text).subarray(0,offset).toString("utf8");
    return [prefix.split("\n").length - 1, prefix.length - prefix.lastIndexOf("\n") - 1];
}
export function delta(before, after) {
    const changes = Object.create(null);
    for (const [name, text] of after) if (before.get(name) !== text) changes[name] = text;
    for (const name of before.keys()) if (!after.has(name)) changes[name] = null;
    return changes;
}
