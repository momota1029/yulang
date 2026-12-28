"""Instrument a disposable tree for a paired comparison of expression collection."""
from pathlib import Path
from subprocess import check_output

src = Path('crates/yu-core/src')
rows = src / 'effect/nominal/syntax/script/rows'
with (src / 'lib.rs').open('a') as f:
    f.write('''
pub mod paired {
    use std::cell::Cell;
    use std::time::Instant;
    thread_local! {
        pub static AFTER: Cell<bool> = const { Cell::new(false) };
        pub static EXPR: Cell<(usize, u128)> = const { Cell::new((0, 0)) };
        static ACTIVE: Cell<bool> = const { Cell::new(false) };
    }

    pub struct Timer(Instant);

    pub fn start() -> Option<Timer> {
        (!ACTIVE.replace(true)).then(|| Timer(Instant::now()))
    }

    impl Drop for Timer {
        fn drop(&mut self) {
            let ns = self.0.elapsed().as_nanos();
            let (n, total) = EXPR.get();
            EXPR.set((n + 1, total + ns));
            ACTIVE.set(false);
        }
    }
}
''')


def baseline(path):
    return check_output(['git', 'show', f'2ea1032779:{path}'], text=True)


p = rows / 'source.rs'
s = p.read_text()
entry = '            source.expr(&f.body, *now)?'
assert s.count(entry) == 1
s = s.replace(entry, '            let _timer = crate::paired::start();\n' + entry)
begin = '    fn apply(&mut self, nodes: &[Node], now: Id) -> Option<Id> {'
end = '    fn emit_operation('
old = baseline(p)
assert s.count(begin) == old.count(begin) == 1
before = old[old.index(begin):old.index(end)]
s = s.replace(begin, begin + '''
        if crate::paired::AFTER.get() {
            self.after_apply(nodes, now)
        } else {
            self.before_apply(nodes, now)
        }
    }

    #[inline(never)]
''' + before.replace('fn apply(', 'fn before_apply(', 1) + '''    #[inline(never)]
''' + begin.replace('fn apply(', 'fn after_apply('))
p.write_text(s)

# The common dispatch table decodes the port in both modes. Only the
# baseline additionally inserts and reads the old diagnostic table.
p = rows / 'graph/origins.rs'
old = baseline(p)
old = old.replace('    pub fn producer_site(', '''    pub(super) fn first_producer(&self, id: Id) -> Option<&Node> {
        if crate::paired::AFTER.get() {
            self.dispatch.producer(id)
        } else {
            self.origins.expressions.get(&id)
        }
    }

    pub fn producer_site(''')
old = old.replace('self.origins.expressions.get(&id)?.clone()', 'self.first_producer(id)?.clone()')
p.write_text(old)
p = rows / 'graph/width.rs'
s = p.read_text()
lookup = 'self.dispatch\n                                .producer(origin)'
assert s.count(lookup) == 1
p.write_text(s.replace(lookup, 'self.first_producer(origin)'))
p = rows / 'graph/representations.rs'
s = p.read_text()
sig = '    pub(in super::super) fn expression_site(&mut self, id: Id, node: &Node) {'
assert s.count(sig) == 1
p.write_text(s.replace(sig, sig + '''
        if !crate::paired::AFTER.get() {
            self.producer_site(id, node);
            self.empty_site(id, node);
            return self.representation_site(id, node);
        }'''))
