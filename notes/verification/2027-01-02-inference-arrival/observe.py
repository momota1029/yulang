"""Install observers only in the private git archive used by reproduce.sh."""
from pathlib import Path
import sys

root = Path(sys.argv[1]).resolve(strict=True)
assert not any((p/'.git').exists() for p in (root, *root.parents))
here = Path(__file__).resolve().parent
rows = root/'crates/yu-core/src/effect/nominal/syntax/script/rows'


def edit(path, old, new):
    file = rows/(path+'.rs')
    source = file.read_text()
    assert source.count(old) == 1, (file, old, source.count(old))
    file.write_text(source.replace(old, new))


def start(path, marker, code):
    source = (rows/(path+'.rs')).read_text()
    assert source.count(marker) == 1
    i = source.index(marker)
    header = source[i:source.index('{',i)+1]
    edit(path, header, header + '\n' + code)


prior = (here.parent/'2027-01-02-inference-supply/supply_trace.rs').read_text()
(rows/'graph/arrival.rs').write_text(prior[:prior.index('impl Graph {')] + (here/'arrival.rs').read_text())
edit('graph', 'mod bound_support;', 'mod bound_support;\nmod arrival;')
edit('graph', 'pub(super) struct Graph {', 'pub(super) struct Graph {\n    audit: arrival::Branch,')
edit('graph', 'self.ports.push(Port::default());', 'self.audit.birth(i); self.ports.push(Port::default());')
start('source', 'fn solve_component(', 'let _arrival = g.arrival_component();')
edit('source', '    let mut dots = Vec::new();\n    let mut results = smallvec::SmallVec::<[(Id, Id); 1]>::new();',
     '    g.arrival_body();\n    let mut dots = Vec::new();\n    let mut results = smallvec::SmallVec::<[(Id, Id); 1]>::new();')
line = 'let valid = handler::collected_body(d, &locals, g, dots, schedule, trial)?;'
edit('source', line, 'g.arrival_collected();\n    ' + line + '\n    g.arrival_leave();')
edit('source', 'self.expr_with(n, |source| source.expression(n, now))',
     'let reply = self.expr_with(n, |source| source.expression(n, now)); self.g.arrival_return(); reply')
edit('graph', 'self.pending.push_back((from, to));', 'self.pending.push_back((from, to)); self.arrival_edge(from, to);')
start('defaults', 'fn solve_from(', 'let _arrival = self.arrival_solve();')
start('graph', 'fn align_with_cut(', 'self.arrival_align();')
# Keep the scalar drain's borrow of pending separate from audit.
edit('graph', 'for (s, t) in self.pending.drain(..) {',
     'for (s, t) in self.pending.drain(..) { self.audit.arrival_dequeue(s,t,true);')
edit('graph', 'while let Some((s, t)) = self.pending.pop_front() {',
     'while let Some((s, t)) = self.pending.pop_front() { self.audit.arrival_dequeue(s,t,false);')
start('graph/upper', 'fn start_upper<const RESUME: bool>', 'self.arrival_upper();')
edit('graph/upper', 'UpperDelta(canonical.then_some(work))', 'self.arrival_result(); UpperDelta(canonical.then_some(work))')
edit('graph/upper', 'if merged != old {', 'self.arrival_send(i,j,merged != old); if merged != old {')
# The bit frontier is the normal path. Raw numeric masks fall back to
# start_upper, which already records the answer before returning early.
start('graph/frontier', 'fn discharge<const RESUME: bool>', 'self.arrival_upper();')
edit('graph/frontier', 'if old == merged {', 'self.arrival_send(i,j,merged != old); if old == merged {')
edit('graph/frontier', 'UpperDelta(RESUME.then(Vec::new))',
     'self.arrival_result(); UpperDelta(RESUME.then(Vec::new))')
