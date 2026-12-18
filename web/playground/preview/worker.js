const urls = {};
const asset = name => urls[name] ?? name;

const symbols = "𝑎𝑏𝑐𝑑𝑒𝑓𝑔ℎ𝑖𝑗𝑘𝑙𝑚𝑛𝑜𝑝𝑞𝑟𝑠𝑡𝑢𝑣𝑤𝑥𝑦𝑧+−=0123456789√()×,⋅≤≥→∑∫C";
const known = new Set();
async function font(name) {
    const response = await fetch(asset(name + ".otf"));
    if (!response.ok) throw Error(name + " を読み込めない");
    return new Uint8Array(await response.arrayBuffer());
}

function serve(session, region, heading) {
    // The previous book is still scrollable until the editor accepts a
    // replacement. A newer edit may supersede even a successful build.
    let current, pending, indexed;
    self.onmessage = ({data}) => {
        const {revision, files, reset, accept, viewport} = data;
        if (accept !== undefined) {
            if (pending?.revision === accept) {
                current?.proof.free();
                current = pending;
                pending = undefined;
            }
            return;
        }
        if (data.query) {
            const {id, file, offset, cursor, complete, sources} = data.query;
            try {
                // A failed layout can still have a complete bibliography.
                // Never take keys from a previous revision of the PDF.
                const citation = indexed === revision ? session.citation(file, cursor, complete) : undefined;
                const answer = JSON.parse(citation ?? session.inspect(JSON.stringify(sources), file, offset, complete));
                self.postMessage({revision, query:id, file, answer});
            } catch (error) {
                if (error instanceof WebAssembly.RuntimeError)
                    self.postMessage({revision, error:String(error), fatal:true});
                else self.postMessage({revision, query:id, file, answer:null});
            }
            return;
        }
        if (data.highlight) {
            const {file, text} = data.highlight;
            try {
                self.postMessage({revision, file, tokens: JSON.parse(session.highlight(text))});
            } catch (error) {
                if (error instanceof WebAssembly.RuntimeError)
                    self.postMessage({revision, error: String(error), fatal: true});
            }
            return;
        }
        if (data.pdf) {
            try {
                if (revision !== current?.revision) throw "紙面の更新後にもう一度試してください。";
                const pdf = current.proof.pdf();
                self.postMessage({revision, pdf}, [pdf.buffer]);
            } catch (e) {
                self.postMessage({revision, exportError: String(e), fatal: e instanceof WebAssembly.RuntimeError});
            }
            return;
        }
        const scroll = !files;
        try {
            if (scroll) {
                if (current?.revision !== revision) return;
                // A scroll reply may be ignored after another viewport
                // change. Only an explicit accept establishes a base.
                current.range = undefined;
            } else {
                pending?.proof.free();
                pending = undefined;
                if (reset) session.reset();
                indexed = revision;
                const proof = session.build(JSON.stringify(files));
                pending = {proof, revision, info: JSON.parse(proof.info())};
            }
            const {proof, info} = scroll ? current : pending;
            const {first, end} = region(info, viewport);
            const patch = !scroll && !reset && current?.range?.first === first && current.range.end === end;
            if (!scroll) pending.range = {first, end};
            const view = patch ? proof.patch(current.proof, first, end) : proof.view(first, end);
            const frame = {...info, ...JSON.parse(view)};
            const paths = new Map();
            for (const page of frame.pages) {
                for (const [key] of patch ? page.items : page) {
                    if (key >= 0 && !known.has(key) && !paths.has(key)) paths.set(key, session.outline(key));
                }
            }
            self.postMessage({revision, frame, paths, scroll, base: patch ? current.revision : undefined});
            for (const key of paths.keys()) known.add(key);
        } catch (e) {
            if (Array.isArray(e)) {
                const [error, file, start, end, line] = e;
                self.postMessage({revision, error, site: {file, start, end, line}});
            } else self.postMessage({revision, scroll, error: String(e), fatal: e instanceof Error});
        }
    };
    self.postMessage({ready: true, heading}, [heading.buffer]);
}

// A file:// worker needs object URLs in its own origin. A served build
// loads the same resources relative to this script.
self.onmessage = async ({data: blobs}) => {
    try {
        for (const [name, data] of Object.entries(blobs ?? {})) {
            urls[name] = data instanceof WebAssembly.Module ? data : URL.createObjectURL(data);
        }
        const {default: init, Preview} = await import(asset("./yumark_preview.js"));
        const [, math, body, heading, {region}] = await Promise.all([
            init({module_or_path: asset("yumark_preview_bg.wasm")}), font("STIXTwoMath-Regular"),
            font("HaranoAjiMincho-Regular"), font("HaranoAjiGothic-Medium"), import(asset("./paper.js")),
        ]);
        serve(new Preview(symbols, math, body, heading), region, heading);
    } catch (e) {
        self.postMessage({error: String(e), fatal: true});
    }
};
