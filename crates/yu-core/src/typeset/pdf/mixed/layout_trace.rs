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

// A carry probe paginates just the pages around a float. A rejected
// trial can even contain a complete set of breaks for the wrong order.
pub(super) fn accepted() {
    if enabled() {
        record(serde_json::json!({"kind":"page-plan"}));
    }
}

pub(super) fn japanese() -> bool {
    static ON: OnceLock<bool> = OnceLock::new();
    *ON.get_or_init(|| std::env::var_os("YUMARK_TRACE_JS").is_some_and(|v| v == "1"))
}

pub(super) fn record_js(value: Value) {
    let _ = writeln!(std::io::stderr().lock(), "YUMARK_JS {value}");
}

pub(super) fn accepted_js() {
    if japanese() {
        record_js(serde_json::json!({"kind":"page-plan"}));
    }
}

// Keep one page of diagnostics until its winner is known. A failed
// search or a later pass for page references starts a fresh trace.
pub(super) struct PageSearch {
    active: bool,
    page: Vec<Value>,
}

impl PageSearch {
    pub(super) fn new(ams: bool) -> Self {
        let active = ams && enabled();
        if active {
            record(serde_json::json!({"kind": "page-search", "method": "tex"}));
        }
        Self {
            active,
            page: vec![],
        }
    }

    pub(super) fn consider(
        &mut self,
        first: usize,
        end: usize,
        paragraph: usize,
        total: u64,
        goal: Option<u64>,
        stretch: u64,
        shrink: u64,
        penalty: Option<i32>,
        cost: Option<i32>,
    ) {
        if self.active {
            let bp = |n: u64| n as f64 / 1000.;
            self.page.push(serde_json::json!({
                "kind": "candidate", "first": first, "end": end, "paragraph": paragraph,
                "total": bp(total), "goal": goal.map(bp), "stretch": bp(stretch), "shrink": bp(shrink),
                "locked": penalty.is_none(), "penalty": penalty, "cost": cost,
            }));
        }
    }

    pub(super) fn choose(&mut self, end: usize, cost: i32) {
        for mut item in self.page.drain(..) {
            item["chosen"] = Value::Bool(item["end"] == end && item["cost"] == cost);
            record(item);
        }
    }
}
