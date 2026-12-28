// File authority stays on the extension host. The webview sees only
// typeset pages, never a workspace root or the contents of a TeX project.
import {basename, dirname, isAbsolute, join, relative, sep} from "node:path";
import {normalize, position} from "./engine.mjs";
import {findServer, invoke} from "./sync.mjs";

const source = /\.(tex|inc|sty|cls|def|bib)$/i;
const inside = file => file && !isAbsolute(file) && !file.includes("\\") &&
    file.split("/").every(part => part && part !== "." && part !== "..");
const unix = path => path.split(sep).join("/");

// UTF-8 byte offsets refer to the original source on the host, which can
// have a BOM and mixed line endings. VS Code addresses UTF-16 line/columns.
export function originalOffset(text, point) {
    const lines = text.match(/[^\r\n]*(?:\r\n?|\n|$)/g);
    const line = lines[point.line] ?? "";
    const start = point.line === 0 && line.startsWith("\uFEFF") ? 1 : 0;
    return Buffer.byteLength(lines.slice(0,point.line).join("") +
        line.slice(0,start+point.character));
}

export function originalPosition(text, offset) {
    const prefix = Buffer.from(text).subarray(0, offset).toString("utf8");
    const clean = normalize(prefix);
    return position(clean,Buffer.byteLength(clean));
}

// Use the nearest literal anchor for a command with no direct spelling
// match. Never use an approximate hit for a write or a replacement range.
function closest(rows, offset, reverse, commands = false) {
    let hit;
    for (const [file, spans] of rows) {
        for (const [a,b,c,d] of spans) {
            const [left,right,other,limit] = reverse ? [c,d,a,b] : [a,b,c,d];
            if (offset >= left && offset < right) {
                if (commands) return {file, offset:other, length:limit-other};
                return {file, offset:other + offset - left, length:right-offset, distance:0};
            }
            if (commands) continue;
            const edge = offset < left ? left : right;
            const distance = Math.abs(edge - offset);
            if (!hit || distance < hit.distance) {
                hit = {file,offset:other + edge - left, length:0,distance};
            }
        }
    }
    return hit;
}

export function texProjection(data, name) {
    if (data.status !== "preview" || !data.originals || !data.spans ||
        typeof data.files?.[basename(data.draft)] !== "string") {
        throw Error("TeX プレビューには新しい Fuzukue が必要です。");
    }
    const files = new Map(Object.entries(data.files));
    const main = basename(data.draft);
    const text = files.get(main);
    files.delete(main);
    files.set(name, text);
    const images = new Map(Object.entries(data.images).map(([key,value]) =>
        [key,Buffer.from(value,"base64")]));
    const originals = new Map(Object.entries(data.originals).filter(([k]) => inside(k)));
    const spans = new Map(Object.entries(data.spans).filter(([k]) => originals.has(k)));
    const commands = new Map(Object.entries(data.commands || {}).filter(([k]) => originals.has(k)));
    // Inputs only participate in forward search. Clicking the resulting
    // text on paper should still reveal the included source file.
    const includes = new Map(Object.entries(data.includes || {}).filter(([k]) => originals.has(k)));
    return {
        files, images, inputs:new Set(data.inputs.filter(inside)), originals,
        pending:data.pending ?? 0, raw:data.raw ?? 0,
        literalCommands:data.literal_commands,
        forward(file, point) {
            const original = originals.get(file);
            if (original === undefined) return;
            const offset = originalOffset(original,point);
            return (closest([[file,includes.get(file) || []]],offset,false,true) ??
                closest([[file,commands.get(file) || []]],offset,false,true) ??
                closest([[file,spans.get(file) || []]],offset,false))?.offset;
        },
        inverse(start,end) {
            if (!(Number.isSafeInteger(start) && Number.isSafeInteger(end) &&
                start >= 0 && start <= end && end <= Buffer.byteLength(text))) return;
            const call = closest(commands,start,true,true);
            const hit = call ?? closest(spans,start,true);
            if (!hit) return;
            const original = originals.get(hit.file);
            return {path:hit.file, text:normalize(original),
                start:originalPosition(original,hit.offset),
                end:originalPosition(original,hit.offset + (call ? hit.length : Math.min(end-start,hit.length)))};
        },
    };
}

export function texSession(workspace, root, name) {
    const folder = workspace.getWorkspaceFolder(root)?.uri.fsPath ?? dirname(root.fsPath);
    const pathFor = uri => uri.scheme === "file" ? unix(relative(folder,uri.fsPath)) : "";
    const path = pathFor(root);
    const fullPath = file => join(folder,file);
    let latest;
    return {
        folder, pathFor, fullPath,
        watches(uri) {
            const key = pathFor(uri);
            return key === path || inside(key) && (latest ? latest.inputs.has(key) : source.test(key));
        },
        async project() {
            const buffers = Object.create(null);
            for (const doc of workspace.textDocuments) {
                if (!doc.isDirty) continue;
                const file = pathFor(doc.uri);
                if (inside(file) && source.test(file) && !file.split("/").some(p => p.startsWith("."))) {
                    buffers[file] = doc.getText();
                }
            }
            const config = workspace.getConfiguration("yumark.sync",root);
            const server = await findServer(config.get("serverPath"));
            const data = await invoke(server,{action:"preview",root:folder,path,buffers});
            latest = texProjection(data,name);
            return latest;
        },
    };
}
