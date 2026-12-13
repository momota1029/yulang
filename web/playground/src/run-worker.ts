/// <reference lib="webworker" />
import init, { Playground } from "./wasm/yu_playground.js";
import wasmUrl from "./wasm/yu_playground_bg.wasm?url";
import type { Response } from "./response";

const worker = self as DedicatedWorkerGlobalScope;
let session: Playground | undefined;

worker.onmessage = async ({ data }: MessageEvent<string>) => {
    try {
        if (!session) {
            await init({ module_or_path: wasmUrl });
            session = new Playground();
        }
        const start = performance.now();
        const output = JSON.parse(session.run(data));
        output.workerMs = performance.now() - start;
        worker.postMessage(output);
    } catch (error) {
        // A Wasm trap invalidates the entire instance. Never replay partial output.
        worker.postMessage({failed: String(error)} satisfies Response);
    }
};
