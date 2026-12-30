import {maxZip} from "./limits.js";

// Share fonts and Wasm across the batch. Only one request is in flight, so
// stopping the worker also stops a typesetter stuck in a manuscript.
export async function renderPDFs(projects, {signal, progress} = {}) {
    const pdfs = new Map();
    let worker, project, total = 0;
    async function request(message, timeout) {
        signal?.throwIfAborted();
        let timer, abort;
        try {
            return await new Promise((resolve, reject) => {
                abort = () => reject(signal.reason);
                signal?.addEventListener("abort", abort, {once: true});
                timer = setTimeout(() => reject(new Error(
                    project.lang === "ja" ? "組版または PDF の作成がタイムアウトしました。" :
                        "Typesetting or PDF export timed out.")), timeout);
                worker.onerror = event => reject(new Error(event.message || "Worker failed"));
                worker.onmessage = ({data}) => {
                    if (data.revision !== message.revision) return;
                    if (data.error || data.exportError) {
                        reject(Object.assign(new Error(data.error || data.exportError), {site: data.site}));
                    } else {
                        resolve(data);
                    }
                };
                worker.postMessage(message);
            });
        } finally {
            clearTimeout(timer);
            signal?.removeEventListener("abort", abort);
        }
    }

    try {
        for (const [index, next] of projects.entries()) {
            project = next;
            signal?.throwIfAborted();
            progress?.(project, index);
            if (!worker) {
                worker = new Worker(new URL("../worker.js", import.meta.url));
                const boot = await request({}, 60000);
                if (!boot.ready) throw new Error("Worker failed to start");
            }
            const revision = index + 1;
            // Request the smallest viewport. The accepted proof contains all
            // pages, even when its initial frame only draws the first page.
            const {frame} = await request({
                revision, files: project.files, english: project.lang === "en",
                reset: true, full: true, viewport: {top: 0, width: 800, height: 0},
            }, 15000);
            if (!frame) throw new Error("Missing proof");
            worker.postMessage({accept: revision});
            const {pdf} = await request({revision, pdf: true}, 30000);
            if (!(pdf instanceof Uint8Array) || !pdf.length) throw new Error("Missing PDF");
            total += pdf.byteLength;
            if (total > maxZip) throw Object.assign(Error("PDF size limit"), {code: "TOO_LARGE"});
            pdfs.set(project.id, pdf);
        }
        return pdfs;
    } catch (error) {
        signal?.throwIfAborted();
        throw Object.assign(error, {project});
    } finally {
        worker?.terminate();
    }
}
