// The packer supplies the matching bindgen module as a data URL.
self.onmessage = async ({data: parts}) => {
    try {
        const {default: start, dispatch} = await import(runtime);
        // Compile while decompressing. The common code and the two
        // ends of the app image form one unmodified WebAssembly binary.
        const stream = new ReadableStream({
            async start(controller) {
                for (const encoded of parts) {
                    const bytes = Uint8Array.fromBase64
                        ? Uint8Array.fromBase64(encoded)
                        : Uint8Array.from(atob(encoded), ch => ch.charCodeAt(0));
                    const body = new Blob([bytes]).stream().pipeThrough(new DecompressionStream("gzip"));
                    for await (const chunk of body) controller.enqueue(chunk);
                }
                controller.close();
            },
        });
        const response = new Response(stream, {headers: {"Content-Type": "application/wasm"}});
        await start({module_or_path: response});
        self.onmessage = ({data: {revision, id, value}}) => {
            try {
                self.postMessage(JSON.parse(dispatch(BigInt(revision), id, value)));
            } catch (e) {
                // A rejected operation leaves both the revision and the
                // screen in place. A Wasm trap cannot be resumed safely.
                if (typeof e !== "string") throw e;
                self.postMessage({error: e});
            }
        };
        self.postMessage({ready: true});
    } catch (e) {
        self.postMessage({fatal: String(e)});
    }
};
