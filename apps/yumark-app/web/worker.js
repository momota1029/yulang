// Decode in base64 groups, then let the consumer pull gzip output.
// This also works on file: pages where WebKit cannot stream a Blob.
function inflate(encoded) {
    let at = 0;
    return new ReadableStream({
        pull(controller) {
            if (at === encoded.length) return controller.close();
            const block = encoded.slice(at, at + 65536);
            at += block.length;
            if (Uint8Array.fromBase64) {
                controller.enqueue(Uint8Array.fromBase64(block));
            } else {
                const s = atob(block);
                const bytes = new Uint8Array(s.length);
                for (let i = 0; i < s.length; ++i) bytes[i] = s.charCodeAt(i);
                controller.enqueue(bytes);
            }
        }
    }).pipeThrough(new DecompressionStream("gzip"));
}

// Restore directly into Wasm memory. Never collect a second, fully
// expanded copy of a paper. Both range headers and data can straddle
// arbitrary chunk boundaries, including the initial 4-byte page count.
async function restore(memory, stream) {
    const reader = stream.getReader();
    const header = new Uint8Array(8);
    const words = new DataView(header.buffer);
    let heap, offset = 0, remaining = 0, used = 0;
    for (;;) {
        const {value, done} = await reader.read();
        if (done) break;
        let i = 0;
        while (i < value.length) {
            if (remaining) {
                const n = Math.min(remaining, value.length - i);
                heap.set(value.subarray(i, i + n), offset);
                offset += n;
                remaining -= n;
                i += n;
                continue;
            }
            const size = heap ? 8 : 4;
            const n = Math.min(size - used, value.length - i);
            header.set(value.subarray(i, i + n), used);
            i += n;
            used += n;
            if (used !== size) continue;
            used = 0;
            const first = words.getUint32(0, true);
            if (!heap) {
                memory.grow(first - memory.buffer.byteLength / 65536);
                heap = new Uint8Array(memory.buffer);
            } else {
                remaining = words.getUint32(4, true);
                if (!remaining || first < offset || first + remaining > heap.length)
                    throw Error("Invalid snapshot range");
                offset = first;
            }
        }
    }
    if (!heap || used || remaining) throw Error("Incomplete snapshot");
}

self.onmessage = async ({data: [code, state]}) => {
    try {
        const module = new Response(inflate(code), {headers: {"Content-Type": "application/wasm"}});
        const image = inflate(state);
        const {instance} = await WebAssembly.instantiateStreaming(module);
        const {memory, yumark_buffer: buffer, yumark_dispatch: dispatch} = instance.exports;
        await restore(memory, image);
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
