/// <reference lib="webworker" />
import type { Analysis } from "./assist";
import init, { Repl } from "./wasm/yu_playground.js";
import wasmUrl from "./wasm/yu_playground_bg.wasm?url";

export type Reply = {
    kind: "done" | "more" | "error" | "failed";
    text: string;
    editorError?: string;
    tokens?: Analysis["files"][number]["tokens"];
};

const worker = self as DedicatedWorkerGlobalScope;
const ready = init({ module_or_path: wasmUrl }).then(() => new Repl());

worker.onmessage = async ({ data }: MessageEvent<{ source: string; input: string }>) => {
    try {
        const session = await ready;
        const reply: Reply = JSON.parse(session.submit(data.source, data.input));
        if (reply.kind !== "more" && !data.input.trimStart().startsWith(":")) {
            reply.tokens = JSON.parse(session.highlight(data.input.trimEnd()));
        }
        worker.postMessage(reply);
    } catch (error) {
        // The UI discards this instance after a trap.
        worker.postMessage({ kind: "failed", text: String(error) } satisfies Reply);
    }
};
