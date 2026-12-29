"""Record inclusive and exclusive body work in a private release build."""
from pathlib import Path
import sys

base = Path(sys.argv[1])/"crates/yu-core/src/effect/nominal/syntax"
module = base/"script"
name = "crate::effect::nominal::syntax::script::BodyWork"
tail = module/"effects/tail.rs"
s = tail.read_text()
mark = "let bound_at = bound.pc;"
assert s.count(mark) == 1
s = s.replace(mark, f"let mut _timer = {name}::begin(&f.body, 0, self.steps.len());\n        " + mark)
mark = "        result\n    }\n\n    pub(in super::super) fn dictionary_body"
assert s.count(mark) == 1
tail.write_text(s.replace(mark, "        _timer.emitted(self.steps.len());\n" + mark))
rows = module/"rows/source.rs"
s = rows.read_text()
pos = s.index("let mut locals", s.index("fn solve_component("))
rows.write_text(s[:pos] + f"let _timer = fs.first().map(|f| {name}::begin(&f.body, fs.len(), 0));\n    " + s[pos:])
script = base/"script.rs"
s = script.read_text()
mark = "let mut script = Script::new(code, d.steps, d.publish)"
assert s.count(mark) == 1
s = s.replace(mark, "BodyWork::report();\n        " + mark)
s += r"""
struct BodyWork {
    start: std::time::Instant,
    id: usize,
    before: usize,
    emitted: usize,
}
struct OpenWork {
    node: Node,
    rows: usize,
    ns: u128,
    children: u128,
    steps: usize,
    nested: usize,
}
#[derive(Default)]
struct WorkData {
    stack: Vec<usize>,
    rows: Vec<OpenWork>,
}
std::thread_local! {
    static BODY_WORK: std::cell::RefCell<WorkData> = std::cell::RefCell::default();
}
impl BodyWork {
    fn begin(node: &Node, rows: usize, before: usize) -> Self {
        let id = BODY_WORK.with_borrow_mut(|d| {
            let id = d.rows.len();
            d.stack.push(id);
            d.rows.push(OpenWork { node: node.clone(), rows, ns: 0, children: 0, steps: 0, nested: 0 });
            id
        });
        Self {start: std::time::Instant::now(), id, before, emitted: 0}
    }

    fn emitted(&mut self, n: usize) {self.emitted = n.saturating_sub(self.before);}

    fn report() {
        BODY_WORK.with_borrow_mut(|d| {
            assert!(d.stack.is_empty());
            let mut out = String::new();
            use std::fmt::Write;
            for w in d.rows.drain(..) {
                let r = w.node.text_range();
                let src = w.node.text().to_string();
                let sample = src.as_bytes().iter().take(24).map(|b| format!("{b:02x}")).collect::<String>();
                writeln!(&mut out,"body_work {} {} {} {} {} {} {} {}",w.rows,u32::from(r.start()),
                    u32::from(r.end()), w.ns, w.ns - w.children,w.steps,w.nested,sample).unwrap();
            }
            eprint!("{}",out);
        });
    }
}
impl Drop for BodyWork {
    fn drop(&mut self) {
        let ns = self.start.elapsed().as_nanos();
        BODY_WORK.with_borrow_mut(|d| {
            assert_eq!(d.stack.pop(),Some(self.id));
            d.rows[self.id].ns = ns;
            d.rows[self.id].steps = self.emitted;
            if let Some(&caller) = d.stack.last() {
                d.rows[caller].children += ns;
                d.rows[caller].nested += self.emitted;
            }
        })
    }
}
"""
script.write_text(s)
