import wasmUrl from "./wasm/yu_playground_bg.wasm?url";

// A tab can outlive a deployment. Keep its compiled program and inline the
// worker scripts so restarting either worker never needs the old asset URLs.
let compiled: Promise<WebAssembly.Module> | undefined;

async function compile() {
    const response = await fetch(wasmUrl);
    if (!response.ok) throw new Error(`Yuami WebAssembly: HTTP ${response.status}`);
    if (response.headers.get("Content-Type") === "application/wasm" && WebAssembly.compileStreaming) {
        return WebAssembly.compileStreaming(response);
    }
    return WebAssembly.compile(await response.arrayBuffer());
}

export type RuntimeWorker = ReturnType<typeof startWorker>;

export function startWorker<T>(
    WorkerType: new () => Worker,
    receive: (reply: T) => void,
    failed: (message: string) => void,
) {
    const worker = new WorkerType();
    let stopped = false;
    worker.onmessage = ({data}: MessageEvent<T>) => {
        if (!stopped) receive(data);
    };
    worker.onerror = event => {
        if (!stopped) failed(event.message || "Worker error");
    };
    // The module is shared, but each worker gets its own Wasm instance and
    // memory. Enqueue initialization before any requests, even on a cold load.
    compiled ??= compile().catch(error => {
        compiled = undefined;
        throw error;
    });
    const ready = compiled.then(module => {
        if (!stopped) worker.postMessage(module);
    });
    return {
        postMessage(data: unknown) {
            ready.then(() => {
                if (!stopped) worker.postMessage(data);
            }).catch(error => {
                if (!stopped) failed(String(error));
            });
        },
        terminate() {
            stopped = true;
            worker.terminate();
        },
    };
}
