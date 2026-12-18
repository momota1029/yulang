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

export function draw(container, frame, width) {
    container.style.width = width + "px";
    while (container.children.length > frame.pages.length) container.lastChild.remove();
    for (const [i, items] of frame.pages.entries()) {
        let canvas = container.children[i];
        if (!canvas) {
            canvas = document.createElement("canvas");
            canvas.dataset.page = i;
            canvas.setAttribute("aria-label", (i + 1) + " 頁");
            container.append(canvas);
        }
        if (samePage(painted.get(canvas), frame, width, items)) continue;
        canvas.style.width = width + "px";
        const height = width * frame.height / frame.width;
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
