const urls = {};
const asset = name => urls[name] ?? name;

const symbols = "𝑎𝑏𝑐𝑑𝑒𝑓𝑔ℎ𝑖𝑗𝑘𝑙𝑚𝑛𝑜𝑝𝑞𝑟𝑠𝑡𝑢𝑣𝑤𝑥𝑦𝑧+−=0123456789√()×.,⋅<>≠≤≥∈→⇒∑∫C[]{}|‖";
const known = new Set();
let english = false;
const t = (ja, en) => english ? en : ja;
async function font(name) {
    const response = await fetch(asset(name + ".otf"));
    if (!response.ok) throw Error(t(name + " を読み込めない", "Cannot load " + name));
    return new Uint8Array(await response.arrayBuffer());
}

function serve(session, region, heading) {
    // The previous book is still scrollable until the editor accepts a
    // replacement. A newer edit may supersede even a successful build.
    let current, pending, indexed;
    // Only inspect attachments on demand. Reuse a tab's syntax for manual
    // searches in the same revision, including a failed typesetting.
    const scanned = new Map();
    let scanRevision;
    function attachment(revision, file, text) {
        if (revision !== scanRevision) {
            scanned.clear();
            scanRevision = revision;
        }
        if (!scanned.has(file)) {
            const raw = session.attachment(file, text);
            scanned.set(file, raw ? JSON.parse(raw) : null);
        }
        return scanned.get(file);
    }

    function lookup(revision, {sources, file, cursor, complete, selection}) {
        const wanted = selection || (!complete && indexed === revision && session.citation_key(file, cursor));
        if (!complete && !wanted) return {note:t("検索する文献キーを選択してください", "Select a citation key to look up.")};
        const hits = [], skipped = [], names = new Map();
        for (const path of Object.keys(sources).sort()) {
            const view = attachment(revision, path, sources[path]);
            if (!view) { skipped.push(path); continue; }
            for (const [key, range, line] of view.keys) {
                if (complete) {
                    // A raw key must be insertable without escaping or interpolation.
                    if (!key || /["\\%\p{Cc}]/u.test(key)) continue;
                    if (!names.has(key)) names.set(key, new Set());
                    names.get(key).add(path);
                } else if (key === wanted) {
                    hits.push([path, t(line + " 行目　", "Line " + line + "  ") + key, range]);
                }
            }
        }
        if (complete) {
            for (const key of Array.from(names.keys()).sort()) {
                hits.push([key, t("添付資料　", "Attached  ") + Array.from(names.get(key)).join(t("、", ", "))]);
            }
        }
        const notes = [];
        if (!hits.length) notes.push(complete ? t("添付資料に入力候補がありません", "No suggestions in attachments.") : t("添付資料に同名の文献キーがありません", "No matching keys in attachments."));
        if (skipped.length) notes.push(t("解析できなかった資料　", "Could not read  ") + skipped.join(t("、", ", ")));
        return {hits, note:notes.join("\n")};
    }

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
                if (data.query.attachments) {
                    const answer = lookup(revision, data.query);
                    self.postMessage({revision, query:id, file, answer});
                    return;
                }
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
                const tokens = file.endsWith(".yu") ? JSON.parse(session.highlight(text))
                    : attachment(revision, file, text)?.tokens ?? [];
                self.postMessage({revision, file, tokens});
            } catch (error) {
                if (error instanceof WebAssembly.RuntimeError)
                    self.postMessage({revision, error: String(error), fatal: true});
            }
            return;
        }
        if (data.pdf) {
            try {
                if (revision !== current?.revision) throw t("紙面の更新後にもう一度試してください。", "Try again after the preview updates.");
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
                english = data.english;
                if (revision !== scanRevision) scanned.clear();
                indexed = revision;
                const proof = session.build(JSON.stringify(files), english);
                pending = {proof, revision, info: JSON.parse(proof.info())};
            }
            const {proof, info} = scroll ? current : pending;
            const {first, end} = region(info, viewport);
            const patch = !scroll && !reset && !data.full && current?.range?.first === first && current.range.end === end;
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
self.onmessage = async ({data: {blobs, lang}}) => {
    english = lang === "en";
    try {
        for (const [name, data] of Object.entries(blobs ?? {})) {
            urls[name] = data instanceof WebAssembly.Module ? data : URL.createObjectURL(data);
        }
        const {default: init, Preview} = await import(asset("./yumark_preview.js"));
        const [, math, body, heading, {region}] = await Promise.all([
            init({module_or_path: asset("yumark_preview_bg.wasm")}), font("latinmodern-math"),
            font("HaranoAjiMincho-Regular"), font("HaranoAjiGothic-Medium"), import(asset("./paper.js")),
        ]);
        serve(new Preview(symbols, math, body, heading), region, heading);
    } catch (e) {
        self.postMessage({error: String(e), fatal: true});
    }
};
