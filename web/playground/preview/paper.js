// Immutable font set for this document. Each outline is sent once per worker.
const glyphs = new Map();

export function remember(paths) {
    for (const [key, path] of paths) {
        const at = path.indexOf(" ");
        glyphs.set(key, {em: Number(path.slice(0, at)), shape: new Path2D(path.slice(at + 1))});
    }
}

// The source map can change even when an entire page is visually
// unchanged. Reuse only its pixels and compare all drawing operands.
const painted = new WeakMap();
function samePage(previous, frame, width, items) {
    if (!previous || previous.width !== width || previous.ratio !== devicePixelRatio ||
        previous.w !== frame.width || previous.h !== frame.height ||
        previous.items.length !== items.length) return false;
    for (let i = 0; i < items.length; ++i) {
        const a = previous.items[i], b = items[i];
        if (a.length !== b.length) return false;
        for (let j = 0; j < a.length; ++j) if (a[j] !== b[j]) return false;
    }
    return true;
}

// Keep one page on either side. The worker uses exactly the same geometry
// when a new layout changes the sheet size or shortens the document.
const gap = 24;
export function region(frame, viewport) {
    const unit = frame.width * 96 / 72;
    const width = viewport.zoom ? unit * viewport.zoom : Math.max(100, viewport.width - 2 * gap);
    const height = width * frame.height / frame.width;
    const stride = height + gap;
    const total = frame.count * stride + gap;
    const top = Math.max(0, Math.min(viewport.top, total - viewport.height));
    const first = Math.max(0, Math.floor(top / stride) - 1);
    const end = Math.min(frame.count, Math.ceil((top + viewport.height) / stride) + 1);
    return {first, end, width, height, stride, total, percent: Math.round(width / unit * 100)};
}

export function draw(container, frame, {width, height, total}) {
    container.style.width = width + 2 * gap + "px";
    container.style.height = total + "px";
    const existing = new Map();
    for (const canvas of [...container.children]) {
        const i = Number(canvas.dataset.page);
        if (i < frame.first || i >= frame.first + frame.pages.length) canvas.remove();
        else existing.set(i, canvas);
    }
    for (const [offset, items] of frame.pages.entries()) {
        const i = frame.first + offset;
        let canvas = existing.get(i);
        if (!canvas) {
            canvas = document.createElement("canvas");
            canvas.dataset.page = i;
            canvas.setAttribute("aria-label", (i + 1) + " 頁");
            container.insertBefore(canvas, container.children[offset] ?? null);
        }
        canvas.style.top = gap + i * (height + gap) + "px";
        canvas.style.left = gap + "px";
        if (samePage(painted.get(canvas), frame, width, items)) continue;
        canvas.style.width = width + "px";
        canvas.style.height = height + "px";
        const density = Math.min(Math.max(devicePixelRatio, 1.5), 4096 / Math.max(width, height));
        canvas.width = Math.max(1, Math.round(width * density));
        canvas.height = Math.max(1, Math.round(height * density));
        const ctx = canvas.getContext("2d", {alpha: false});
        ctx.fillStyle = "#fff";
        ctx.fillRect(0, 0, canvas.width, canvas.height);
        const sx = canvas.width / frame.width, sy = canvas.height / frame.height;
        let last;
        for (const item of items) {
            const [key, x, y, size] = item;
            const ink = item.at(-1);
            if (ink !== last) {
                ctx.fillStyle = ctx.strokeStyle = "#" + ink.toString(16).padStart(6, "0");
                last = ink;
            }
            if (key >= 0) {
                const {em, shape} = glyphs.get(key);
                ctx.setTransform(sx * size / em, 0, 0, -sy * size / em, sx * x, sy * y);
                ctx.fill(shape);
            } else {
                ctx.setTransform(sx, 0, 0, sy, sx * x, sy * y);
                if (key === -1) {
                    ctx.lineWidth = item[5];
                    ctx.beginPath();
                    ctx.moveTo(0, 0);
                    ctx.lineTo(item[3], item[4]);
                    ctx.stroke();
                } else {
                    ctx.fillRect(0, 0, item[3], item[4]);
                }
            }
        }
        painted.set(canvas, {width, ratio: devicePixelRatio, w: frame.width, h: frame.height, items});
    }
}
