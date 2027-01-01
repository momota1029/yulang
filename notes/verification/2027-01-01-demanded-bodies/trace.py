"""Add provenance to each solve_in in a disposable, already instrumented tree."""
import sys
from pathlib import Path

root = Path(sys.argv[1]) / 'crates/yu-core'
r = root / 'src/effect/nominal/syntax/script/rows'
assert (root / 'examples/inference_work.rs').exists()


def edit(p, pat, sub):
    text = p.read_text()
    assert text.count(pat) == 1, pat
    p.write_text(text.replace(pat, sub))


p = root / 'examples/inference_work.rs'
edit(p, 'let mut cut = None;', 'eprintln!("file {}", path.file_stem().unwrap().to_str().unwrap()); let mut cut = None;')
p = r / 'source/handler.rs'
for name in ['fn solve_in(', 'pub(super) fn resolve_entry(', 'pub(super) fn resolve(', 'pub(super) fn solve_body(']:
    edit(p, name, '#[track_caller]\n' + name)
edit(p, 'crate::inference_work(0, g.work_ports());', '''
    let location = std::panic::Location::caller();
    eprintln!("origin {}:{} {} {}", location.file().rsplit_once("rows/").unwrap().1, location.line(), g.work_ports(), dots.len());
    crate::inference_work(0, g.work_ports());''')
p = r / 'source.rs'
edit(p, 'let valid = handler::solve_body(d, &locals, g, dots, schedule)?;', '''
    thread_local! {
        static SEEN: std::cell::RefCell<HashMap<Node,usize>> = Default::default();
    }
    let f = fs[0];
    let id = SEEN.with_borrow_mut(|t| {
        let n = t.len();
        *t.entry(f.body.clone()).or_insert(n)
    });
    eprintln!("decl {} {}", id, d.link.is_some_and(|l| l.in_bundled_program(&f.body)));
    let valid = handler::solve_body(d, &locals, g, dots, schedule)?;''')
