/// <reference lib="webworker" />
import { initSync, Playground } from "./wasm/yu_playground.js";
import type { Response } from "./response";

const worker = self as DedicatedWorkerGlobalScope;
let session: Playground;

worker.onmessage = ({ data }: MessageEvent<WebAssembly.Module | {source:string; revision?:number; memberStart?:number}>) => {
    try {
        if (data instanceof WebAssembly.Module) {
            initSync({module: data});
            session = new Playground();
            return;
        }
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
