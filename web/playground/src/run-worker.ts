/// <reference lib="webworker" />
import init, { Playground } from "./wasm/yu_playground.js";
import wasmUrl from "./wasm/yu_playground_bg.wasm?url";
import type { Response } from "./response";

const worker = self as DedicatedWorkerGlobalScope;
const ready = init({ module_or_path: wasmUrl }).then(() => new Playground());

worker.onmessage = async ({ data }: MessageEvent<{source:string; revision?:number; memberStart?:number}>) => {
    try {
        const session = await ready;
        if (data.revision !== undefined) {
            if (data.memberStart !== undefined) {
                const names = JSON.parse(session.members(data.source, data.memberStart));
                worker.postMessage({revision:data.revision, memberStart:data.memberStart, names});
                return;
            }
            const analysis = JSON.parse(session.analyze(data.source));
            worker.postMessage({revision:data.revision, analysis});
            return;
        }
        const start = performance.now();
        const output = JSON.parse(session.run(data.source));
        output.workerMs = performance.now() - start;
        worker.postMessage(output);
    } catch (error) {
        // A Wasm trap invalidates the entire instance. Never replay partial output.
        worker.postMessage({failed: String(error)} satisfies Response);
    }
};
