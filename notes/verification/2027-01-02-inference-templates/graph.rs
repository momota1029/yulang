// Appended to graph.rs in the observation build only.
struct TraceId(usize);
impl Default for TraceId {
    fn default() -> Self {
        use std::sync::atomic::{AtomicUsize, Ordering};
        static NEXT: AtomicUsize = AtomicUsize::new(1);
        Self(NEXT.fetch_add(1, Ordering::Relaxed))
    }
}
impl Clone for TraceId {
    fn clone(&self) -> Self {
        Self::default()
    }
}
impl Graph {
    pub(super) fn trace_branch(&self) -> usize {
        self.trace_id.0
    }
    pub(super) fn trace_op(&self, args: std::fmt::Arguments<'_>) {
        eprintln!("OP {} {args}", self.trace_branch());
    }
    pub(super) fn trace_slot(&self, i: Id) -> String {
        let p = &self.ports[i];
        let mut value = template_mask(p.lower) | (p.upper.map_or(0, |b| 1 + template_mask(b)) << 7);
        for flag in [
            p.annotated(),
            p.top(),
            p.dividing(),
            p.arrow.is_some(),
            p.item.is_some(),
            p.has_product(),
            p.has_variant(),
            self.computations.contains_key(&i),
            self.locals.contains_key(&i),
            self.signatures.contains_key(&i),
        ] {
            value = (value << 1) | flag as usize;
        }
        format!("p{i}:{value}:{:?}", p.closed_number)
    }
    pub(super) fn trace_target(&self, target: CallTarget) -> String {
        match target {
            CallTarget::Value(p) => self.trace_slot(p),
            CallTarget::Direct(i) => format!("d{i}"),
        }
    }
    pub(super) fn trace_row(&self, i: Id) -> String {
        format!(
            "r{i}:{}:{}:{}",
            self.rows[i].len(),
            self.operations.iter().filter(|(row, _)| *row == i).count(),
            self.choices.contains(&i) as u8
        )
    }
}
