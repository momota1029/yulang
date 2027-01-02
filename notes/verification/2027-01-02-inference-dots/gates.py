"""In a trace archive, mark the first evaluated blocker at selected guards."""
from pathlib import Path
import sys

root = Path(sys.argv[1]).resolve(strict=True)
if any((p / ".git").exists() for p in (root, *root.parents)):
    raise ValueError("expected a private archive")
lib = root / 'crates/yu-core/src'
graph = lib / 'effect/nominal/syntax/script/rows/graph'
with (lib / "dot_spans.rs").open('a') as out:
    out.write("""
pub(crate) fn gate(value: bool, name: &str, print_when: bool) -> bool {
    if value == print_when && detail() { eprintln!("GATE {name}"); }
    value
}
""")


def change(s, old, new):
    assert s.count(old) == 1, (old,s.count(old))
    return s.replace(old, new)


def wrap(s, expr, label, when=True):
    gate = f'crate::dot_spans::gate({expr}, "{label}", {str(when).lower()})'
    return change(s, expr, gate)


def instrument(file, first, last, fn):
    s = file.read_text()
    i = s.index(first)
    j = s.index(last, i)
    file.write_text(s[:i] + fn(s[i:j]) + s[j:])


def cut(s):
    for expr, name in [
        ('!self.indexed_writes.is_empty()', 'writes'),
        ('self.may_meet_option_inputs()', 'option'),
        ('self.casts.is_some()', 'casts'),
        ('self.has_top', 'top'),
        ('self.families.is_some()', 'family'),
        ('!self.spreads.is_empty()', 'spread'),
        ('!self.product_bounds.is_empty()', 'product'),
        ('self.has_dense_operations()', 'dense'),
        ('self.defaults.iter().any(|d| d.thunk || d.missing.is_some())', 'conditional')
    ]:
        s = wrap(s, expr, "cut." + name)
    return s


def leaves(s):
    for expr, name in [
        ('self.ports == g.ports.len()', 'port-count'),
        ('g.product_bounds.is_empty()', 'product'),
        ('shapes.unstructured(d.from)', 'source'),
        ('shapes.unstructured(d.to)', 'target'),
        ('Self::same_shared_observations(g, shapes)', 'shared'),
    ]:
        s = wrap(s, expr, "leaves." + name, False)
    return s


def writes(s):
    for expr, name in [
        ('!self.writes_seeded', 'seed'),
        ('g.casts.is_some()', 'cast'),
        ('g.families.is_some()', 'family'),
        ('g.may_meet_option_inputs()', 'option'),
        ('!model.unstructured(out)', 'operator'),
        ('!model.list(s).is_some_and(|a| model.unstructured(a))', 'list'),
        ('!model.unstructured(k)', 'key'),
        ('!model.unstructured(rhs)', 'value'),
        ('old.is_some_and(|o| !model.unstructured(o))', 'old'),
        ('g.before.edges().any(|(s, t)| root(s) != root(t))', 'edges'),
        ('!matches!(model.head(*i), shape::Shape::Arrow(x,y) if root(x) == root(y))', 'reference'),
        ('p.upper.is_some() && !model.unstructured(i)', 'cap'),
        ('ranges.contains(&root(k))', 'range'),
    ]:
        s = wrap(s, expr, 'writes.' + name)
    return s


d = graph / 'default_shapes.rs'
instrument(d, 'fn solve_cut_from(', 'let initial = self.pending.len();', cut)
instrument(d, 'fn observe(&mut self, g:', 'fn same_shared_observations', leaves)
s = d.read_text()
s = wrap(s, 'cut.leaves && same_width && self.product_bounds.is_empty()', 'cut.unaligned', False)
s = wrap(s, '!shared_prefix && !self.product_inputs.is_empty()', 'cut.unsaved', False)
s = wrap(s, 'self.resume_defaults(alignment.cut, alignment.saved.unwrap_or(open))', 'cut.resume-failed', False)
d.write_text(s)
w = graph / 'envelope/writes.rs'
instrument(w, 'fn independent_writes(', '\n}', writes)
s = w.read_text()
s = change(s, 'if let Some(m) = model {', '''if model.is_none() && crate::dot_spans::detail() { eprintln!("GATE writes.no-model"); }
        if let Some(m) = model {''')
s = wrap(s, 'self.try_sequence_writes(m).is_some()', 'writes.trial-failed', False)
s = change(s, '                    return Some(true);', '''                    if crate::dot_spans::detail() { eprintln!("GATE writes.fused"); }
                    return Some(true);''')
w.write_text(s)
p = Path(sys.argv[2]) / 'probe.rs'
s = change(p.read_text(), 'for pass in 0..=4 {', 'for pass in [0, 0] {')
s = change(s, 'for input in &inputs {', '''eprintln!("PASS");
            for input in &inputs {''')
p.write_text(s)
