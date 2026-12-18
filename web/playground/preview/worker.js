const urls = {};
const asset = name => urls[name] ?? name;

const symbols = "𝑎𝑏𝑐𝑑𝑒𝑓𝑔ℎ𝑖𝑗𝑘𝑙𝑚𝑛𝑜𝑝𝑞𝑟𝑠𝑡𝑢𝑣𝑤𝑥𝑦𝑧+−=0123456789√()×,⋅≤≥→∑∫C";
const known = new Set();
async function font(name) {
    const response = await fetch(asset(name + ".otf"));
    if (!response.ok) throw Error(name + " を読み込めない");
    return new Uint8Array(await response.arrayBuffer());
}

// A file:// worker needs object URLs in its own origin. A served build
// loads the same resources relative to this script.
self.onmessage = async ({data: blobs}) => {
    for (const [name, blob] of Object.entries(blobs ?? {})) urls[name] = URL.createObjectURL(blob);
    try {
        const {default: init, Preview} = await import(asset("./yumark_preview.js"));
        const [, math, body, heading] = await Promise.all([
            init({module_or_path: asset("yumark_preview_bg.wasm")}), font("STIXTwoMath-Regular"), font("HaranoAjiMincho-Regular"), font("HaranoAjiGothic-Medium"),
        ]);
        const session = new Preview(symbols, math, body, heading);
        self.onmessage = ({data: {revision, files, reset}}) => {
            try {
                if (reset) session.reset();
                const frame = JSON.parse(session.build(JSON.stringify(files)));
                const paths = new Map();
                for (const page of frame.pages) {
                    for (const [key] of page) {
                        if (key >= 0 && !known.has(key) && !paths.has(key)) paths.set(key, session.outline(key));
                    }
                }
                self.postMessage({revision, frame, paths});
                for (const key of paths.keys()) known.add(key);
            } catch (e) {
                self.postMessage({revision, error: String(e), fatal: e instanceof Error});
            }
        };
        self.postMessage({ready: true});
    } catch (e) {
        self.postMessage({error: String(e), fatal: true});
    }
};
