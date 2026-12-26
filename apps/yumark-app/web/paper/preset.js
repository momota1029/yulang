// A numeric example applies only to its complete draft. An omitted
// slot means the original text, including line endings, never "any".
let decodedPresets;
async function readPresets() {
    const bytes = Uint8Array.fromBase64
        ? Uint8Array.fromBase64(packedPresets)
        : Uint8Array.from(atob(packedPresets), c => c.charCodeAt(0));
    const stream = new Response(bytes).body.pipeThrough(new DecompressionStream("gzip"));
    return new Response(stream).json();
}

matchPreset = (values, typing) => {
    const index = presetKeys.findIndex(key =>
        key.every((v, i) => values[i] === (v ?? base[i])));
    if (index >= 0) {
        const changes = (decodedPresets ??= readPresets()).then(frames => frames[index]);
        return {changes};
    }
    if (typing && presetKeys.some(key => key.every((v, i) =>
        v === null ? values[i] === base[i] : v.startsWith(fields[i].value)))) {
        return {partial:true};
    }
    return null;
};
