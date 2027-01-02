// Appended to rows.rs in the observation build only.
thread_local! {
    static RECORD_EXPR: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    static OCCURRENCES: std::cell::RefCell<HashMap<(Node,Node),usize>> = Default::default();
}
fn template_id(n: &Node) -> usize {
    OCCURRENCES.with_borrow_mut(|ids| {
        let next = ids.len();
        *ids.entry((n.ancestors().last().unwrap(), n.clone()))
            .or_insert(next)
    })
}
struct TemplateScope(bool);
impl TemplateScope {
    fn start(kind: &str, data: std::fmt::Arguments<'_>) -> Self {
        eprintln!("+ {kind} {data}");
        Self(RECORD_EXPR.replace(kind == "E"))
    }
}
impl Drop for TemplateScope {
    fn drop(&mut self) {
        RECORD_EXPR.set(self.0);
        eprintln!("-");
    }
}
fn template_mask(b: Bound) -> usize {
    let mut v = ((b.unit as usize) << 5) | ((b.range as usize) << 6);
    for (k, a) in [Base::Int, Base::Rat, Base::Float, Base::Bool, Base::Str]
        .into_iter()
        .enumerate()
    {
        v |= (b.scalars.contains(a) as usize) << k;
    }
    v
}
