async function load() {
    bar.setAttribute("aria-busy", "true");
    try {
        const data = await loadPart(bar.dataset.variants);
        return await unpack(data);
    } catch {
        // A failed request must be retried even if its last reader has
        // already gone back to the initial page and discarded the result.
        loading = undefined;
        return null;
    } finally {
        bar.removeAttribute("aria-busy");
    }
}
