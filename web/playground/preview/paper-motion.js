// Keep the chosen edge of a soft wrap until the host changes the selection.
// The shared engine owns the reading order and preferred horizontal position.
export function paperMotion(surface) {
    let last, aim;
    function reset() {
        last = aim = undefined;
    }
    function remember(file, byte, p, x) {
        last = {file, byte, page: p.page, row: p.row, paragraph: p.paragraph, x};
    }
    function matches(file, byte, p, x) {
        return last && last.file === file && last.byte === byte && last.page === p.page &&
            last.row === p.row && last.paragraph === p.paragraph && Math.abs(last.x - x) < .01;
    }
    function move(frame, page, file, point, key) {
        const {map} = frame;
        let pin;
        // A fresh layout can change map indices without moving the caret.
        if (last?.file === file && last.byte === point) {
            for (const [i, entry] of map.entries.entries()) {
                if ((entry.file || map.file) !== file) continue;
                const {source, placement: p} = entry;
                if (source.start === point && matches(file, point, p, p.left)) { pin = 2 * i; break; }
                if (source.end === point && matches(file, point, p, p.right)) { pin = 2 * i + 1; break; }
            }
        }
        const result = surface(frame).step(page, file, point, key, pin, aim);
        if (!result) return;
        const {Moved: next} = JSON.parse(result);
        if (!next) return null;
        const entry = map.entries[next.index], p = entry.placement;
        const name = entry.file || map.file, byte = next.right ? entry.source.end : entry.source.start;
        aim = next.aim ?? undefined;
        remember(name, byte, p, next.right ? p.right : p.left);
        return {file: name, byte, through: next.through ? entry : undefined};
    }
    return {move, reset, remember, matches};
}
