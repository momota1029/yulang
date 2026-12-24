// A native document names sibling figures. The editor owns the file
// handles and supplies each revision's original bytes separately.
import {execFile} from "node:child_process";
import {lstat, open} from "node:fs/promises";
import {join} from "node:path";
import {executable} from "./engine.mjs";

const FILE = 16 * 1024 * 1024, TOTAL = 4 * FILE;
export function figureName(name) {
    return typeof name === "string" && Buffer.byteLength(name) <= 255 &&
        /^(?![. ])[\p{Alphabetic}\p{Number}_. -]+\.(png|jpe?g|pdf)$/iu.test(name) &&
        !/^(?:con|aux|prn|nul|com[0-9]|lpt[0-9]) *\./i.test(name);
}

async function readFigure(folder, name, remaining, t) {
    if (!figureName(name)) throw Error(t("図のファイル名を確認してください。","Expected a sibling figure."));
    // TeX previews provide a private set of in-memory images. A name
    // outside that set must never fall through to the filesystem.
    if (folder instanceof Map) {
        const data = folder.get(name);
        if (!Buffer.isBuffer(data) || data.length > Math.min(FILE,remaining)) {
            throw Error(t("TeX の図を表示できません。","Cannot load TeX figure. ") + name);
        }
        return data;
    }
    const path = join(folder,name);
    const error = () => Error(t("原稿の隣にある図を読み込めません。","Cannot read the figure beside the manuscript. ") + name);
    const before = await lstat(path).catch(() => { throw error(); });
    if (!before.isFile()) throw error();
    if (before.size > Math.min(FILE,remaining)) {
        throw Error(t("図の容量が上限を超えました。","Figure byte limit exceeded. ") + name);
    }
    const file = await open(path,"r").catch(() => { throw error(); });
    try {
        const after = await file.stat();
        if (!after.isFile() || before.dev !== after.dev || before.ino !== after.ino ||
            before.size !== after.size) throw error();
        const data = Buffer.alloc(after.size);
        let at = 0;
        while (at < data.length) {
            const {bytesRead} = await file.read(data,at,data.length-at,at);
            if (!bytesRead) throw error();
            at += bytesRead;
        }
        const end = await file.stat();
        if (end.size !== after.size || end.mtimeMs !== after.mtimeMs) throw error();
        return data;
    } finally { await file.close(); }
}

export async function pdfBytes(engine, revision, folder, check, t) {
    const reply = await engine.request({op:"pdf",revision});
    check();
    if (Buffer.isBuffer(reply)) return reply;
    const names = reply.required_images;
    if (!Array.isArray(names) || !names.length) throw Error(String(reply.error));
    const images = Object.create(null);
    let remaining = TOTAL;
    // Register every input before reading any of them, including figures
    // on pages that the user has not opened in the preview.
    for (const name of names) check(name);
    for (const name of names) {
        const data = await readFigure(folder,name,remaining,t);
        check();
        remaining -= data.length;
        images[name] = data.toString("base64");
    }
    const pdf = await engine.request({op:"pdf_with_images",revision,images});
    check();
    if (!Buffer.isBuffer(pdf)) throw Error(String(pdf.error));
    return pdf;
}

// The webview receives only validated PNG or JPEG data. The helper renders
// single-page PDF figures without opening files or running annotations.
async function decode(dir, folder, name, signal, t, op) {
    const bytes = await readFigure(folder,name,FILE,t);
    signal.throwIfAborted();
    return new Promise((resolve,reject) => {
        const child = execFile(executable(dir,"yumark_canvas"),[op,name],
            {windowsHide:true,encoding:"buffer",timeout:20000,maxBuffer:FILE,signal},
            (error,data) => {
                if (error || !data.length)
                    return reject(Error(t("図を表示できません。","Cannot preview figure. ") + name));
                resolve(data);
            });
        child.stdin.on("error",reject);
        child.stdin.end(bytes);
    });
}

export const previewBytes = (dir,folder,name,signal,t) =>
    decode(dir,folder,name,signal,t,"--preview-figure");

// The native file runner measures the source image before line breaking.
// Pass the same intrinsic sizes in memory, including for unsaved chapters.
export async function measureFigures(dir,folder,files,cache,signal,t) {
    const names = new Set();
    for (const [path,text] of files) {
        if (!path.endsWith(".yu") || !text.includes("\\graphic(")) continue;
        for (const [,name] of text.matchAll(/"([^"\r\n]{1,255})"/gu)) {
            if (figureName(name)) names.add(name);
            if (names.size >= 256) break;
        }
        if (names.size >= 256) break;
    }
    for (const name of cache.keys()) if (!names.has(name)) cache.delete(name);
    const sizes = Object.create(null);
    for (const name of names) {
        signal.throwIfAborted();
        if (cache.get(name) === undefined) {
            // Watch this name while measuring it. A cancellation leaves it
            // pending for the next snapshot. A missing file is cached as null.
            cache.set(name, undefined);
            // Do not block editing if a figure is absent. The preview will
            // identify it, and export will require the complete set.
            try {
                const data = await decode(dir,folder,name,signal,t,"--figure-size");
                signal.throwIfAborted();
                cache.set(name, JSON.parse(data.toString("utf8")));
            } catch {
                signal.throwIfAborted();
                cache.set(name, null);
            }
        }
        if (cache.get(name)) sizes[name] = cache.get(name);
    }
    if (Object.keys(sizes).length) files.set(".yumark-media",JSON.stringify(sizes));
    else files.delete(".yumark-media");
}
