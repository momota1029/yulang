/// <reference lib="webworker" />
import init, { Repl } from "./wasm/yu_playground.js";
import wasmUrl from "./wasm/yu_playground_bg.wasm?url";

export type Reply = { kind: "done" | "more" | "error" | "failed"; text: string };

const worker = self as DedicatedWorkerGlobalScope;
const ready = init({ module_or_path: wasmUrl }).then(() => new Repl());

worker.onmessage = async ({ data }: MessageEvent<{ source: string; input: string }>) => {
    try {
        const session = await ready;
        worker.postMessage(JSON.parse(session.submit(data.source, data.input)));
    } catch (error) {
        // The UI discards this instance after a trap.
        worker.postMessage({ kind: "failed", text: String(error) } satisfies Reply);
    }
};
