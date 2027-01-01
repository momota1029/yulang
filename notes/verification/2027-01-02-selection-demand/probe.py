"""Trace every scalar batch output in a disposable tree. No changes to the timed builds."""
import sys
from pathlib import Path

vm = Path(sys.argv[1]) / "crates/yu-core/src/recursive/branch/vm"
rs = vm.with_suffix(".rs")


def patch(path, old, new, n=1):
    src = path.read_text()
    assert src.count(old) == n, old
    path.write_text(src.replace(old, new))


patch(rs, "struct Atom {", "struct Atom {\n    trace: Trace,")
patch(rs, "Self::Atom(Atom { tag: None, value })", "Self::Atom(Atom { tag: None, value, trace: Trace(0) })")
for function, param in [("write_bit", "bit: bool"), ("copy_scalar", "value: &Value")]:
    mark = f"fn {function}(&mut self, {param}) {{"
    patch(rs, mark, mark + "\n        if let Self::Atom(a) = self { a.trace.0 = 0; }")
patch(rs, "let Self::Atom(Atom {\n", "let Self::Atom(Atom {\n            trace: _,\n", 2)
patch(rs, "Self::Atom(v) => Some(v),", "Self::Atom(v) => { v.trace.note(false); Some(v) },", 3)
patch(vm/"choices.rs", "=> to.copy_scalar(&a.value),", "=> { a.trace.note(false); to.copy_scalar(&a.value) },")
patch(rs, "let mut walks = lists::Walks::default();", """
        let _trace = TraceRun::new();
        let mut walks = lists::Walks::default();""")
patch(vm/"select.rs", "dst.copy_scalar(pair[b].scalar(image, inputs)?);", """
                let src = pair[b].scalar(image, inputs)?;
                let parent = match pair[b] {
                    Source::Cell(i) => match &inputs[i as usize] {
                        Slot::Atom(a) => a.trace.0,
                        _ => unreachable!(),
                    },
                    _ => 0,
                };
                dst.copy_scalar(src);
                let Slot::Atom(a) = dst else { unreachable!() };
                a.trace = super::Trace::new(to, parent, self.first, self.test.is_some(),
                    matches!(src, Value::Num(_)), pair[0] == pair[1]);""")
with rs.open("a") as f:
    f.write(r"""
// Treat copies into pending frames and deferred captures conservatively.
struct Trace(usize);
struct TraceEvent {
    slot: usize, parent: usize, group: usize, branch: bool, integer: bool, same: bool,
    read: usize, forwarded: usize, cloned: bool, needed: bool,
}
thread_local! {
    static LOG: std::cell::RefCell<(usize, Vec<TraceEvent>)> = Default::default();
}
impl Trace {
    fn note(&self, cloned: bool) {
        if self.0 == 0 { return; }
        LOG.with_borrow_mut(|(offset, events)| {
            if self.0 > *offset {
                let event = &mut events[self.0 - 1 - *offset];
                if cloned { event.cloned = true; } else { event.read += 1; }
            }
        });
    }
    fn new(slot: usize, parent: usize, group: usize, branch: bool, integer: bool, same: bool) -> Self {
        LOG.with_borrow_mut(|(offset, events)| {
            let parent = parent.saturating_sub(*offset);
            if parent != 0 { events[parent-1].forwarded += 1; }
            events.push(TraceEvent { slot, parent, group, branch, integer, same,
                read: 0, forwarded: 0, cloned: false, needed: false });
            Self(*offset + events.len())
        })
    }
}
impl Clone for Trace {
    fn clone(&self) -> Self {
        self.note(true);
        Self(self.0)
    }
}
struct TraceRun(usize);
impl TraceRun {
    fn new() -> Self { Self(LOG.with_borrow(|(_, v)| v.len())) }
}
impl Drop for TraceRun {
    fn drop(&mut self) {
        LOG.with_borrow_mut(|(offset, events)| {
            if events.len() == self.0 { return; }
            assert_eq!(self.0, 0);
            let mut read = std::collections::BTreeSet::new();
            let mut used = std::collections::BTreeSet::new();
            let mut groups = std::collections::BTreeSet::new();
            for i in (0..events.len()).rev() {
                let e = &mut events[i];
                assert!(e.read >= e.forwarded);
                if e.read > 0 || e.cloned { read.insert(e.slot); }
                e.needed |= e.read > e.forwarded || e.cloned;
                if e.needed {
                    used.insert(e.slot);
                    groups.insert(e.group);
                    let p = e.parent;
                    if p > 0 { events[p-1].needed = true; }
                }
            }
            let mut sums = [[0usize; 12]; 4];
            for e in events.iter() {
                for (k, include) in [true, e.branch, e.integer, e.branch && e.integer].into_iter().enumerate() {
                    if !include {continue;}
                    let row = &mut sums[k];
                    row[0]+=1;
                    for (i, yes) in [
                        e.read > 0, e.cloned, e.read == 0 && !e.cloned, !read.contains(&e.slot),
                        e.forwarded > 0, e.read > e.forwarded, !e.needed, !used.contains(&e.slot),
                        !groups.contains(&e.group), e.same, e.read == 1 && e.forwarded == 1 && !e.cloned
                    ].into_iter().enumerate() { row[i+1] += yes as usize; }
                }
            }
            for (name,row) in ["all","branch","int","branch_int"].into_iter().zip(sums) {
                eprintln!("{name} {row:?}");
            }
            *offset += events.len();
            events.clear();
        });
    }
}
""")
