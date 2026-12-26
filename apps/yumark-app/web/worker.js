// The publisher has already checked, initialized and compared this
// instance with the HTML. Only its changed memory travels with the app.
function inflate(encoded, type) {
    const bytes = Uint8Array.fromBase64
        ? Uint8Array.fromBase64(encoded)
        : Uint8Array.from(atob(encoded), ch => ch.charCodeAt(0));
    // A worker on a file: page can read the bytes directly. Going
    // through a Blob stream here fails with NotReadableError on WebKit.
    const body = new Response(bytes).body.pipeThrough(new DecompressionStream("gzip"));
    return new Response(body, {headers: {"Content-Type": type}});
}

function restore(memory, image) {
    const ranges = new DataView(image);
    const pages = ranges.getUint32(0, true);
    memory.grow(pages - memory.buffer.byteLength / 65536);
    const heap = new Uint8Array(memory.buffer);
    for (let i = 4; i < image.byteLength;) {
        const offset = ranges.getUint32(i, true);
        const length = ranges.getUint32(i + 4, true);
        i += 8;
        heap.set(new Uint8Array(image, i, length), offset);
        i += length;
    }
}

self.onmessage = async ({data: [code, state]}) => {
    try {
        const [{instance}, image] = await Promise.all([
            WebAssembly.instantiateStreaming(inflate(code, "application/wasm")),
            inflate(state, "application/octet-stream").arrayBuffer(),
        ]);
        const {memory, yumark_buffer: buffer, yumark_dispatch: dispatch} = instance.exports;
        restore(memory, image);
        const encoder = new TextEncoder();
        const decoder = new TextDecoder("utf-8", {fatal: true});
        self.onmessage = ({data}) => {
            try {
                const bytes = encoder.encode(JSON.stringify(data));
                const input = buffer(bytes.length);
                new Uint8Array(memory.buffer, input, bytes.length).set(bytes);
                const length = dispatch();
                const output = buffer(length);
                const reply = decoder.decode(new Uint8Array(memory.buffer, output, length));
                self.postMessage(JSON.parse(reply));
            } catch (e) {
                // A Wasm trap, unlike a rejected operation, cannot be resumed.
                self.postMessage({fatal: String(e)});
            }
        };
        self.postMessage({ready: true});
    } catch (e) {
        self.postMessage({fatal: String(e)});
    }
};
