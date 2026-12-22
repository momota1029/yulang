const resources = {};
const asset = name => resources[name] ?? name;

const symbols = ""; // Use the engine’s standard math repertoire.
const known = new Set();
let english = false;
const t = (ja, en) => english ? en : ja;
async function font(name) {
    // Offline fonts already arrived as immutable blobs. A restart can
    // read the same data again after these buffers leave the worker.
    const source = asset(name + ".otf");
    if (source instanceof Blob) return new Uint8Array(await source.arrayBuffer());
    const response = await fetch(source);
    if (!response.ok) throw Object.assign(Error("Cannot load " + name), {font: name});
    return new Uint8Array(await response.arrayBuffer());
}

// Typeset a temporary inline string with the surrounding paragraph.
// Encode every scalar, including quotes, interpolation and delimiters.
// Neither the draft store nor the session serving PDFs sees this copy.
function spellingView(files, {file, start, end, block}) {
    const original = files[file];
    const before = original.slice(0, start), raw = original.slice(start, end);
    const literal = Array.from(raw, c => "\\u{" + c.codePointAt(0).toString(16) + "}").join("");
    const call = '\\std::text::str::repeat("' + literal + '", 1);';
    // A lone embedding requests RenderBlock. Pair the string with an
    // empty inline so this remains an ordinary text paragraph. A display
    // can touch prose on both sides without blank lines in the source.
    const lead = block ? "\n\n" : "";
    const tail = block ? '\\std::text::str::repeat("", 1);\n\n' : "";
    const replacement = lead + call + tail;
    const bytes = new TextEncoder();
    const offset = bytes.encode(before).length;
    const length = bytes.encode(raw).length;
    return {
        json: JSON.stringify({...files, [file]: before + replacement + original.slice(end)}),
        range: {file, offset, length, generated: replacement.length, lead: lead.length, call: call.length},
    };
}

// Project the replacement's shaped clusters back to their original byte
// positions. Other ranges, including enclosing calls, can straddle the splice.
function restoreRanges(map, {file, offset, length, generated, lead, call}) {
    const limit = offset + generated;
    const original = n => n < limit ? n : n + length - generated;
    let paragraph, origin;
    for (const entry of map.entries) {
        if ((entry.file || map.file) !== file) continue;
        const {source, placement: p} = entry;
        if (entry.kind === "embedding" && source.start === offset + lead && source.end === offset + lead + call) {
            if (p.paragraph !== paragraph || p.bytes.start >= origin + length) {
                paragraph = p.paragraph;
                // A block owns its whole paragraph, even if the viewport
                // starts on the next page of a very long displayed formula.
                origin = lead ? 0 : p.bytes.start;
            }
            entry.kind = "spelling";
            source.start = offset + p.bytes.start - origin;
            source.end = offset + p.bytes.end - origin;
        } else {
            source.start = original(source.start);
            source.end = original(source.end);
        }
    }
}

// Each message contains a fresh structured clone of the file-name to
// string map. Compare the sources directly, including any attachments.
function sameFiles(a, b) {
    const names = Object.keys(a);
    return names.length === Object.keys(b).length && names.every(name =>
        Object.hasOwn(b, name) && a[name] === b[name]);
}

function diagnostic(error) {
    if (Array.isArray(error)) {
        const [message, file, start, end, line] = error;
        return {error: message, site: {file, start, end, line}};
    }
    return {error: String(error), fatal: error instanceof Error};
}

function serve(session, region, body, heading, roman, editorVersion) {
    // The previous book is still scrollable until the editor accepts a
    // replacement. A newer edit may supersede even a successful build.
    let current, pending, indexed, editing, canonical;
    // The last session build can serve both books. It also survives a
    // temporary IME view, which has no exportable proof of its own.
    // Drop each owner before releasing its reference to the Wasm object.
    function release(result) {
        result?.display?.free();
        const proof = result?.proof;
        if (proof && proof !== current?.proof && proof !== pending?.proof && proof !== canonical?.proof)
            proof.free();
    }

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
                const previous = current;
                current = pending;
                pending = undefined;
                release(previous);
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
                if (revision !== current?.revision || !current.proof) throw t("紙面の更新後にもう一度試してください。", "Try again after the preview updates.");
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
                const previous = pending;
                const switching = data.spelling || previous?.requestedSpelling || current?.requestedSpelling;
                pending = {revision, requestedSpelling: Boolean(data.spelling)};
                release(previous);
                // A plain Typeset request still executes the manuscript.
                // A new build (even one that fails) replaces the citation
                // index, so its predecessor can no longer be reused.
                const matches = switching && canonical && !reset &&
                    canonical.english === data.english && sameFiles(canonical.files, files);
                const reuse = matches && !data.preedit;
                const draft = data.spelling && !matches;
                if (reset || (!data.spelling && !reuse)) {
                    const stale = canonical;
                    canonical = undefined;
                    release(stale);
                }
                if (reset) {
                    session.reset();
                    editing?.free();
                    editing = undefined;
                }
                english = data.english;
                if (revision !== scanRevision) scanned.clear();
                // Changed commands stay literal until the cursor leaves.
                // Keep the old book for undo, but expose neither its PDF
                // nor its citation index for the temporary source.
                indexed = data.preedit || draft ? undefined : revision;
                if (reuse) {
                    pending.proof = canonical.proof;
                    if (data.spelling) {
                        const {file, start, end} = data.spelling;
                        pending.display = session.reveal?.(pending.proof, file, start, end);
                    }
                } else if (!data.spelling) {
                    pending.proof = session.build(JSON.stringify(files), english);
                    if (!data.preedit) canonical = {files, english, proof: pending.proof};
                }
                // While editing a command, keep the original labels, notes
                // and counters. Only replace the ink of the checked scope.
                if (draft && canonical && !reset && canonical.english === data.english) {
                    const {file, start, end, originalEnd} = data.spelling;
                    const old = canonical.files[file], text = files[file];
                    if (old && old.slice(0, start) === text.slice(0, start) &&
                        old.slice(originalEnd) === text.slice(end) &&
                        sameFiles(canonical.files, {...files, [file]: old})) {
                        pending.display = session.reveal_as(canonical.proof, file, start, originalEnd,
                            text.slice(start, end));
                    }
                }
                // The Wasm reveal result already maps to the manuscript.
                // Only the literal fallback needs JS range restoration.
                if (data.spelling && !pending.display) {
                    const {json, range} = spellingView(files, data.spelling);
                    editing ??= session.editing_session();
                    try {
                        pending.display = editing.build(json, english);
                        pending.spelling = range;
                    } catch (error) {
                        // Keep a matching true paper if an effectful
                        // command cannot be replaced by an inline string.
                        if (!pending.proof || error instanceof Error) throw error;
                    }
                } else if (editing) {
                    editing.free();
                    editing = undefined;
                }
                pending.info = JSON.parse((pending.display || pending.proof).info());
                if (reuse) pending.info.canonicalReused = true;
                if (draft) pending.info.draft = true;
                if (pending.display && !pending.spelling) pending.info.revealed = true;
                if (pending.display && pending.proof) pending.info.pdfCount = JSON.parse(pending.proof.info()).count;
            }
            const result = scroll ? current : pending;
            const {info, spelling} = result;
            const proof = result.display || result.proof;
            const {first, end} = region(info, viewport);
            const patch = !scroll && !reset && !data.full && !result.display && !current?.display &&
                proof !== current?.proof && current?.range?.first === first && current.range.end === end;
            if (!scroll) pending.range = {first, end};
            const view = patch ? proof.patch(current.proof, first, end) : proof.view(first, end);
            const frame = {...info, ...JSON.parse(view)};
            if (spelling) restoreRanges(frame.map, spelling);
            const paths = new Map();
            for (const page of frame.pages) {
                for (const [key] of patch ? page.items : page) {
                    if (key >= 0 && !known.has(key) && !paths.has(key)) paths.set(key, session.outline(key));
                }
            }
            self.postMessage({revision, frame, paths, scroll, base: patch ? current.revision : undefined});
            for (const key of paths.keys()) known.add(key);
        } catch (e) {
            self.postMessage({revision, scroll, ...diagnostic(e)});
        }
    };
    self.postMessage({ready: true, body, heading, roman, editorVersion},
        [body.buffer, heading.buffer, ...roman.map(face => face.buffer)]);
}

// A file:// worker needs object URLs in its own origin for module imports.
// A served build loads the same resources relative to this script.
self.onmessage = async ({data: {blobs}}) => {
    try {
        for (const [name, data] of Object.entries(blobs ?? {})) {
            resources[name] = data instanceof WebAssembly.Module || name.endsWith(".otf")
                ? data : URL.createObjectURL(data);
        }
        const wasm = asset("yumark_preview_bg.wasm");
        const engine = Promise.all([
            import(asset("./yumark_preview.js")),
            wasm instanceof WebAssembly.Module ? wasm : fetch(wasm),
        ]).then(async ([api, module]) => {
            await api.default({module_or_path: module});
            return api;
        });
        const optional = import(asset("./roman-fonts.js"));
        const [{Preview, editor_version}, math, body, heading, {region}, roman, script] = await Promise.all([
            engine, font("latinmodern-math"),
            font("HaranoAjiMincho-Regular"), font("HaranoAjiGothic-Medium"), import(asset("./paper.js")),
            optional.then(({default: faces}) => Promise.all(faces.map(font))).catch(() => []),
            optional.then(({script}) => script && font(script)).catch(() => null),
        ]);
        const session = new Preview(symbols, math, body, heading);
        const added = roman.length && session.add_roman(...roman);
        if (script) session.add_script(script);
        serve(session, region, body, heading, added ? roman : [], editor_version());
    } catch (e) {
        self.postMessage({error: String(e), missingFont: e?.font, fatal: true});
    }
};
