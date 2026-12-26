// Only small amounts of data already in this document qualify. A change
// before the browser is idle (including restoring a URL) uses the same cache.
function idle(task) {
    if (typeof requestIdleCallback === "function") requestIdleCallback(task);
    else setTimeout(task, 0);
}
idle(() => {
    if (loading) return;
    loading = load();
    loading.catch(() => { loading = undefined; });
});
