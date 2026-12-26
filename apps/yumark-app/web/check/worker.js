// Run the worker code in a private scope with this function. No requests.
const parts = pieces => new ReadableStream({
    start(c) {
        for (const part of pieces) c.enqueue(part);
        c.close();
    }
});
const buffer = Uint8Array.of(
    2,0,0,0,
    0,0,0,0, 3,0,0,0, 7,0,8,
    255,255,0,0, 3,0,0,0, 9,10,11,
    255,255,1,0, 1,0,0,0, 12
);
const expected = new Uint8Array(2 * 65536);
expected.set([7,0,8]);
expected.set([9,10,11],65535);
expected[131071] = 12;
for (let size = 1; size <= buffer.length; ++size) {
    const pieces = [];
    for (let i = 0; i < buffer.length; i += size) pieces.push(buffer.subarray(i, i + size));
    const memory = new WebAssembly.Memory({initial:1});
    new Uint8Array(memory.buffer)[1] = 123;
    await restore(memory, parts(pieces));
    const after = new Uint8Array(memory.buffer);
    if (!expected.every((v,i) => after[i] === v)) throw Error("split at " + size);
}
for (const bad of [buffer.slice(0,2), buffer.slice(0,9), buffer.slice(0,14),
    buffer.slice(0,-1), buffer.with(8,0), buffer.with(-7,2), buffer.with(16,0).with(15,0)]) {
    const memory = new WebAssembly.Memory({initial:1});
    let rejected = false;
    try { await restore(memory, parts([bad])); } catch { rejected = true; }
    if (!rejected) throw Error("accepted malformed snapshot");
}
return true;
