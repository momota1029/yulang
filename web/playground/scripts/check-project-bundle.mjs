import assert from "node:assert/strict";
import {BlobReader, BlobWriter, Uint8ArrayReader, ZipReader, ZipWriter} from "@zip.js/zip.js";
import {bundle, unbundle} from "../projects/bundle.js";

const bytes = text => new TextEncoder().encode(text);
const projects = ["ja", "en"].map((lang, i) => ({
    id: "browser-only-" + i, rev: 2, updated: Date.now(), name: 'CON:/\\?*" 論文 📝', folder: "研究 " + i, lang,
    files: {"main.yu": "題 " + i, "refs.bib": "@book{clé}", "データ.csv": "あ,い\n1,2"},
    active: "refs.bib",
}));
const pdfs = new Map(projects.map(({id}, i) => [id, bytes("%PDF-" + i)]));
const expected = projects.map(({id, rev, updated, ...manuscript}) => manuscript);
function decode(text) {
    const source = JSON.parse(text);
    assert.equal(source.format, "yumark");
    assert.equal(source.version, 1);
    return source;
}

async function contents(blob) {
    const reader = new ZipReader(new BlobReader(blob), {useWebWorkers: false, checkCrc32: true});
    const result = new Map();
    for (const entry of await reader.getEntries()) result.set(entry.filename, await entry.getData(new BlobWriter()));
    await reader.close();
    return result;
}

const source = await bundle(projects, {source: true});
assert.equal(source.type, "application/zip");
assert.deepEqual(await unbundle(source, decode), expected);
assert.equal((await contents(source)).size, 3);
assert.ok(!Buffer.from(await source.arrayBuffer()).includes("browser-only-"));

const both = await bundle(projects, {source: true, pdfs});
assert.deepEqual(await unbundle(both, decode), expected);
const files = await contents(both);
assert.equal(files.size, 5);
for (const [i, project] of projects.entries()) {
    const base = "00" + (i + 1) + "-CON_ 論文 📝";
    assert.equal(await files.get(base + ".pdf").text(), "%PDF-" + i);
    const book = decode(await files.get(base + ".yumark.json").text());
    assert.deepEqual(book.files, project.files);
    assert.equal(book.active, project.active);
}

const onlyPDF = await bundle(projects, {source: false, pdfs});
const proofs = await contents(onlyPDF);
assert.equal(proofs.size, 2);
assert.ok([...proofs.keys()].every(path => path.endsWith(".pdf")));
await assert.rejects(unbundle(onlyPDF, decode), {code: "NO_SOURCE"});
await assert.rejects(bundle(projects, {source: true, pdfs: new Map([[projects[0].id, bytes("%PDF")]])}));
await assert.rejects(bundle(Array(257).fill(projects[0]), {source: true}), {code: "TOO_LARGE"});

const stored = Buffer.from(await source.arrayBuffer());
function corrupt(from, to) {
    const copy = Buffer.from(stored);
    // Change both the local headers and the central directory for file names.
    assert.ok(copy.includes(from));
    for (let at = copy.indexOf(from); at >= 0; at = copy.indexOf(from, at + from.length)) {
        copy.write(to, at);
    }
    return new Blob([copy]);
}
await assert.rejects(unbundle(corrupt("main.yu", "rain.yu"), decode), /CRC|signature/i);
await assert.rejects(unbundle(corrupt("001-", "../-"), decode));
await assert.rejects(unbundle(corrupt("002-", "001-"), decode));
await assert.rejects(unbundle(source.slice(0, -5), decode));

// Compressed members are rejected before reading their payload.
const writer = new ZipWriter(new BlobWriter(), {useWebWorkers: false});
await writer.add("yumark-projects.json", new Uint8ArrayReader(bytes(" ".repeat(1024))));
await assert.rejects(unbundle(await writer.close(), decode), {code: "INVALID_BUNDLE"});
console.log("Yumark bundle round trips, PDF selection, archive validation and bounds passed.");
