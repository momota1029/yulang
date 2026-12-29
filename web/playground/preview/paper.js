// Immutable font set for this document. Each outline is sent once per worker.
const glyphs = new Map();

export function remember(paths) {
    for (const [key, path] of paths) {
        const at = path.indexOf(" ");
        const [em, radius] = path.slice(0, at).split(",").map(Number);
        glyphs.set(key, {em, extent: radius / em, shape: new Path2D(path.slice(at + 1))});
    }
}

// The source map can change even when an entire page is visually
// unchanged. Reuse only its pixels and compare all drawing operands.
const painted = new WeakMap();
function changedBand(previous, frame, width, items, pixels) {
    if (!previous || previous.width !== width || previous.ratio !== devicePixelRatio ||
        previous.w !== frame.width || previous.h !== frame.height ||
        previous.items.length !== items.length) return [0, pixels];
    if (previous.items === items) return null;
    let top = pixels, bottom = 0, rotated = false;
    const sy = pixels / frame.height;
    for (let i = 0; i < items.length; ++i) {
        const a = previous.items[i], b = items[i];
        if (a[0] === -5) rotated = a[3] !== 0;
        if (a === b || (a.length === b.length && a.every((x, j) => x === b[j]))) continue;
        // A changed glyph in a turned run has an untransformed y here.
        // Its former pixels can be far from the horizontal dirty band.
        if (rotated) return [0, pixels];
        // Include the old ink that must disappear. Pad for antialiasing
        // and clip on device pixel boundaries, at the actual zoom.
        for (const [key, , y, size] of [a, b]) {
            if (key < 0) return [0, pixels];
            const radius = Math.abs(size) * glyphs.get(key).extent;
            top = Math.min(top, Math.floor((y - radius) * sy) - 2);
            bottom = Math.max(bottom, Math.ceil((y + radius) * sy) + 2);
        }
    }
    return top < bottom ? [Math.max(0, top), Math.min(pixels, bottom)] : null;
}

// Keep one page on either side. The worker uses exactly the same geometry
// when a new layout changes the sheet size or shortens the document.
const gap = 24;
export function region(frame, viewport) {
    const unit = frame.width * 96 / 72;
    const width = viewport.zoom ? unit * viewport.zoom : Math.max(100, viewport.width - 2 * gap);
    const height = width * frame.height / frame.width;
    const stride = height + gap;
    if (frame.slides?.length) {
        const slide = frame.slides[Math.min(viewport.slide ?? 0, frame.slides.length - 1)];
        const step = Math.min(viewport.step ?? 0, slide.end - slide.first - 1);
        // Cache small groups of adjacent overlays. Most step changes need
        // neither a round trip to Wasm nor a canvas repaint.
        const first = slide.first + Math.floor(step / 3) * 3;
        return {first, end: Math.min(first + 3, slide.end), active: slide.first + step,
            width, height, stride, total: stride + gap, percent: Math.round(width / unit * 100)};
    }
    const total = frame.count * stride + gap;
    const top = Math.max(0, Math.min(viewport.top, total - viewport.height));
    const first = Math.max(0, Math.floor(top / stride) - 1);
    const end = Math.min(frame.count, Math.ceil((top + viewport.height) / stride) + 1);
    return {first, end, width, height, stride, total, percent: Math.round(width / unit * 100)};
}

function paint(ink) {
    return "#" + ink.toString(16).padStart(6, "0");
}

export function draw(container, frame, {width, height, total, active}, figures) {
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
            canvas.setAttribute("aria-label", document.documentElement.lang === "en" ? "Page " + (i + 1) : (i + 1) + " 頁");
            container.insertBefore(canvas, container.children[offset] ?? null);
        }
        canvas.hidden = active !== undefined && i !== active;
        canvas.style.top = gap + (active === undefined ? i * (height + gap) : 0) + "px";
        canvas.style.left = gap + "px";
        const density = Math.min(Math.max(devicePixelRatio, 1.5), 4096 / Math.max(width, height));
        const pixels = Math.max(1, Math.round(height * density));
        const previous = painted.get(canvas);
        const band = previous?.figures !== figures ? [0, pixels] : changedBand(previous, frame, width, items, pixels);
        if (previous?.original) {
            // Always restore before applying a worker patch or another edit.
            canvas.getContext("2d").drawImage(previous.original, 0, 0);
            if (band || frame.projection?.page !== i) previous.original = undefined;
        }
        if (!band) {
            if (frame.projection?.page === i) project(canvas, frame);
            continue;
        }
        const [top, bottom] = band;
        const partial = top > 0 || bottom < pixels;
        canvas.style.width = width + "px";
        canvas.style.height = height + "px";
        if (!partial) {
            canvas.width = Math.max(1, Math.round(width * density));
            canvas.height = pixels;
        }
        const ctx = canvas.getContext("2d", {alpha: false});
        ctx.save();
        if (partial) {
            ctx.beginPath();
            ctx.rect(0, top, canvas.width, bottom - top);
            ctx.clip();
        }
        ctx.fillStyle = "#fff";
        ctx.fillRect(0, top, canvas.width, bottom - top);
        const sx = canvas.width / frame.width, sy = canvas.height / frame.height;
        let last, turn;
        // Rotate about a page-space baseline before the device scale.
        // A zero angle ends the run, including inside a partial repaint.
        function place(x, y, ax = 1, ay = ax) {
            if (!turn) {
                ctx.setTransform(sx * ax, 0, 0, sy * ay, sx * x, sy * y);
                return;
            }
            const {c, s, ox, oy} = turn;
            ctx.setTransform(sx*c*ax, sy*s*ax, -sx*s*ay, sy*c*ay,
                sx*(ox+c*(x-ox)-s*(y-oy)), sy*(oy+s*(x-ox)+c*(y-oy)));
        }
        for (const item of items) {
            const [key, x, y, size] = item;
            if (key === -5) {
                turn = size ? {c:Math.cos(size), s:Math.sin(size), ox:x, oy:y} : undefined;
                continue;
            }
            // Replay all overlapping marks, including strokes and rules,
            // in the original order. Skip only provably disjoint glyphs.
            if (partial && !turn && key >= 0) {
                const radius = Math.abs(size) * glyphs.get(key).extent;
                if ((y + radius) * sy < top - 2 || (y - radius) * sy > bottom + 2) continue;
            }
            if (key === -4) {
                const [, , , w, h, name, viewport] = item;
                const figure = figures?.get(name);
                ctx.save();
                place(x, y);
                if (figure && viewport && !viewport[1]) {
                    const [l, t, r, b] = viewport[0];
                    const {width, height} = figure;
                    ctx.drawImage(figure, width*l, height*t, width*(1-l-r), height*(1-t-b), 0, 0, w, h);
                } else if (figure) {
                    const scale = Math.min(w / figure.width, h / figure.height);
                    const dw = figure.width * scale, dh = figure.height * scale;
                    ctx.drawImage(figure, (w - dw) / 2, viewport?.[1] ? h - dh : (h - dh) / 2, dw, dh);
                } else {
                    ctx.strokeStyle = "#81949a";
                    ctx.lineWidth = 1 / sx;
                    ctx.strokeRect(0, 0, w, h);
                }
                ctx.restore();
                continue;
            }
            const ink = item.at(-1);
            if (key === -3) {
                const [, , , , commands, width, dash, gap, fill] = item;
                const path = new Path2D(commands);
                ctx.save();
                place(x, y, size);
                if (fill !== null) {
                    ctx.fillStyle = paint(fill);
                    ctx.fill(path);
                }
                if (width) {
                    ctx.strokeStyle = paint(ink);
                    ctx.lineWidth = width;
                    ctx.lineJoin = "round";
                    if (dash) ctx.setLineDash([dash, gap]);
                    ctx.stroke(path);
                }
                ctx.restore();
                continue;
            }
            if (ink !== last) {
                ctx.fillStyle = ctx.strokeStyle = paint(ink);
                last = ink;
            }
            if (key >= 0) {
                const {em, shape} = glyphs.get(key);
                place(x, y, size / em, -size / em);
                ctx.fill(shape);
            } else {
                place(x, y);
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
        ctx.restore();
        painted.set(canvas, {width, figures, ratio: devicePixelRatio, w: frame.width, h: frame.height, items});
        if (frame.projection?.page === i) project(canvas, frame);
    }
}

// Every copy reads from the same accepted texture. A second keystroke or
// composition cancellation must not accumulate raster rounding or old ink.
function project(canvas, frame) {
    const cache = painted.get(canvas), {width, height} = canvas;
    if (!cache.original) {
        const saved = cache.original = document.createElement("canvas");
        saved.width = width;
        saved.height = height;
        saved.getContext("2d", {alpha: false}).drawImage(canvas, 0, 0);
    }
    const {style, ops} = frame.projection;
    const ctx = canvas.getContext("2d");
    ctx.save();
    for (const {Copy, Clear, Text} of ops) {
        if (Text) {
            ctx.save();
            ctx.scale(width / frame.width, height / frame.height);
            ctx.fillStyle = style.ink;
            ctx.font = style.size + "px " + style.font;
            ctx.fillText(Text.text, Text.rect.left * frame.width, Text.rect.top * frame.height + style.baseline);
            ctx.restore();
            continue;
        }
        const from = Clear ?? Copy.from;
        const x = Math.round(from.left * width), y = Math.round(from.top * height);
        const w = Math.round(from.right * width) - x, h = Math.round(from.bottom * height) - y;
        if (w <= 0 || h <= 0) continue;
        if (Clear) {
            ctx.fillStyle = "#fff";
            ctx.fillRect(x, y, w, h);
        } else {
            ctx.drawImage(cache.original, x, y, w, h, Math.round(Copy.left * width), Math.round(Copy.top * height), w, h);
        }
    }
    ctx.restore();
}
