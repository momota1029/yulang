// A portable bundle contains ordinary v1 .yumark.json manuscripts. Only the
// manifest knows their order, folder, language and unabridged display names.
// No database keys, revisions or local paths travel to another device.
import {
    BlobReader, BlobWriter, Uint8ArrayReader, Uint8ArrayWriter, ZipReader, ZipWriter,
} from "@zip.js/zip.js";

import {MiB, maxProjects, maxZip, maxSource, maxSources} from "./limits.js";

const index = "yumark-projects.json";
const encode = value => new TextEncoder().encode(JSON.stringify(value));

function requireValid(condition, code = "INVALID_BUNDLE") {
    if (!condition) throw Object.assign(new Error(code), {code});
}

function stem({name, folder, lang}, i) {
    requireValid(typeof name === "string" && name.trim() && name.length <= 120 &&
        typeof folder === "string" && folder.length <= 120 && (lang === "ja" || lang === "en"));
    // A numeric prefix disambiguates even identical titles on case-insensitive
    // file systems and keeps Windows device names from becoming path components.
    const safe = name.replace(/[\p{Cc}\p{Cf}\p{Cs}<>:"/\\|?*]+/gu, "_");
    const short = [...safe].slice(0, 48).join("").replace(/[. ]+$/, "");
    return String(i + 1).padStart(3, "0") + "-" + (short || "Yumark");
}

export async function bundle(projects, {source, pdfs = new Map()}) {
    const pdf = pdfs.size > 0;
    requireValid(projects.length && (source || pdf));
    requireValid(projects.length <= maxProjects, "TOO_LARGE");
    const manifest = {format: "yumark-projects", version: 1, pdf, projects: []};
    // PDF streams are already compressed. Use STORE throughout so both input
    // and output are bounded before reading any member of an untrusted ZIP.
    const writer = new ZipWriter(new BlobWriter("application/zip"), {level: 0, useWebWorkers: false});
    let sources = 0, total = 0;
    async function add(path, bytes) {
        total += bytes.byteLength;
        requireValid(total <= maxZip, "TOO_LARGE");
        await writer.add(path, new Uint8ArrayReader(bytes));
    }
    for (const [i, project] of projects.entries()) {
        const base = stem(project, i);
        const {id, name, folder, lang, files, active} = project;
        if (source) {
            const bytes = encode({format: "yumark", version: 1, files, active});
            sources += bytes.length;
            requireValid(bytes.length <= maxSource && sources <= maxSources, "TOO_LARGE");
            manifest.projects.push({name, folder, lang});
            await add(base + ".yumark.json", bytes);
        }
        if (pdf) {
            const bytes = pdfs.get(id);
            requireValid(bytes instanceof Uint8Array && bytes.length);
            await add(base + ".pdf", bytes);
        }
    }
    if (source) await add(index, encode(manifest));
    const result = await writer.close();
    requireValid(result.size <= maxZip, "TOO_LARGE");
    return result;
}

export async function unbundle(file, decode) {
    requireValid(file.size <= maxZip, "TOO_LARGE");
    const reader = new ZipReader(new BlobReader(file), {
        useWebWorkers: false, strictness: "strict", checkOverlappingEntry: true, checkCrc32: true,
    });
    try {
        const entries = new Map();
        let total = 0;
        for await (const entry of reader.getEntriesGenerator()) {
            requireValid(!entry.directory && !entry.encrypted && entry.compressionMethod === 0 &&
                entry.compressedSize === entry.uncompressedSize && !entries.has(entry.filename));
            total += entry.uncompressedSize;
            requireValid(entries.size < 2 * maxProjects + 1 && total <= maxZip, "TOO_LARGE");
            entries.set(entry.filename, entry);
        }
        async function read(entry) {
            const bytes = await entry.getData(new Uint8ArrayWriter());
            return new TextDecoder("utf-8", {fatal: true}).decode(bytes);
        }
        const header = entries.get(index);
        requireValid(header, "NO_SOURCE");
        requireValid(header.uncompressedSize <= MiB, "TOO_LARGE");
        const {format, version, pdf, projects} = JSON.parse(await read(header));
        requireValid(format === "yumark-projects" && version === 1 && typeof pdf === "boolean" &&
            Array.isArray(projects) && projects.length && entries.size === 1 + projects.length * (pdf ? 2 : 1));
        requireValid(projects.length <= maxProjects, "TOO_LARGE");

        // Derive exact member paths from the manifest. No caller-supplied
        // filename is ever used as a destination or a database key.
        let sources = 0;
        const result = [];
        for (const [i, project] of projects.entries()) {
            const base = stem(project, i);
            const entry = entries.get(base + ".yumark.json");
            requireValid(entry);
            sources += entry.uncompressedSize;
            requireValid(entry.uncompressedSize <= maxSource && sources <= maxSources, "TOO_LARGE");
            const {files, active} = decode(await read(entry));
            const {name, folder, lang} = project;
            result.push({name, folder, lang, files, active});
            if (pdf) {
                const proof = entries.get(base + ".pdf");
                requireValid(proof?.uncompressedSize);
                await proof.getData(new WritableStream()); // Verify the CRC, discard generated output.
            }
        }
        return result;
    } finally {
        await reader.close();
    }
}
