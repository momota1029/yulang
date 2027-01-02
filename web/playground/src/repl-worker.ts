/// <reference lib="webworker" />
import type { Analysis } from "./assist";
import { initSync, Repl } from "./wasm/yu_playground.js";

export type Reply = {
    kind: "done" | "more" | "error" | "failed";
    text: string;
    editorError?: string;
    tokens?: Analysis["files"][number]["tokens"];
};

const worker = self as DedicatedWorkerGlobalScope;
let session: Repl;

worker.onmessage = ({ data }: MessageEvent<WebAssembly.Module | { source: string; input: string }>) => {
    try {
        if (data instanceof WebAssembly.Module) {
            initSync({module: data});
            session = new Repl();
            return;
        }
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
