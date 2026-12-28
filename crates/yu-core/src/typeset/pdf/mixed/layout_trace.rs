//! Developer-only comparison with TeX's paragraph and page traces.
//! Positions on sheets and distances use PDF points. The trace retains
//! offsets and dimensions, never the manuscript or a reference PDF.
use serde_json::Value;
use std::io::Write;
use std::sync::OnceLock;

pub(super) fn enabled() -> bool {
    static ON: OnceLock<bool> = OnceLock::new();
    *ON.get_or_init(|| std::env::var_os("YUMARK_TRACE_AMS").is_some_and(|v| v == "1"))
}

pub(super) fn record(value: Value) {
    let _ = writeln!(std::io::stderr().lock(), "YUMARK_AMS {value}");
}
