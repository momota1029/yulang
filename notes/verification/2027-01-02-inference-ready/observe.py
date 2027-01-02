"""Install probes only in an unpacked archive. Never enable Schedule::observed."""
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
root = Path(sys.argv[1]).resolve(strict=True)
assert not any((p / ".git").exists() for p in (root, *root.parents))
src = root / "crates/yu-core/src"
script = src / "effect/nominal/syntax/script"
(src / "ready_probe.rs").write_text((here / "probe.rs").read_text())
with (src / "lib.rs").open("a") as f:
    f.write("\npub mod ready_probe;\n")


def edit(name, before, after):
    path = script / (name + ".rs")
    text = path.read_text()
    assert text.count(before) == 1, (name, before, text.count(before))
    path.write_text(text.replace(before, after))


def before(anchor, code, name="rows"):
    edit(name, anchor, code + "\n" + anchor)


def emit(event):
    return 'if crate::ready_probe::trace() { eprintln!("' + event + '"); }'


edit("bindings", "pub inferred: std::cell::OnceCell<Arc<rows::Scheme>>",
     "pub inferred: crate::ready_probe::Slot<Arc<rows::Scheme>>")
before("let mut initial = revision.as_deref().and_then(Revision::initial_order);",
       "let _group_probe = crate::ready_probe::enter();")
before("let mut waits = LinkedWaits::default();", emit("expansion"))
before("let mut initial = revision.as_deref().and_then(Revision::initial_order);", """
if crate::ready_probe::trace() {
    eprintln!("group {} {} {} {} {} {}", group.len(),
        schedule.preview.is_some() as u8, revision.is_some() as u8,
        schedule.imported.is_some() as u8, schedule.delayed.is_some() as u8,
        schedule.discover.is_some() as u8);
    for (i,f) in group.iter().enumerate() {
        eprint!("slot {i} {:p} {}", &f.inferred, u32::from(f.body.text_range().len()));
        for j in &schedule.edges[i] { eprint!(" {j}"); }
        eprintln!();
    }
}""")
before("for component in order.iter() {", """
if crate::ready_probe::trace() {
    eprint!("wave");
    for (i,f) in group.iter().enumerate() {
        if schedule.scheme(f).is_some() { eprint!(" {i}"); }
    }
    eprintln!();
}""")
before("if schedule.scheme(&group[component[0]]).is_some() {", """
if crate::ready_probe::trace() {
    eprint!("entry");
    for j in component { eprint!(" {j}"); }
    eprintln!();
}""")
for marker, skip in [
    ("if schedule.scheme(&group[component[0]]).is_some() {", "known"),
    ("&& suspended.waiting(component, group, schedule)\n                {", "held"),
    ("if rev.restore(component, group, schedule, &mut pending) {", "restore"),
    ("if schedule.delayed.is_some() && schedule.restore_delayed(component, group, self) {", "restore")
]:
    edit("rows", marker, marker + "\n" + emit(skip))
edit("rows", "imported::Step::Restored => continue,",
     "imported::Step::Restored => {" + emit("restore") + "continue},")
before("schedule.defer(*owner, Rc::as_ptr(&group[target]));", emit("head"))
edit("rows", "source::component(self, &members, schedule, &mut buffers)", """
    let detail = crate::ready_probe::trace();
    let keys = if detail {
        let plain = !self.missed_slot.get()
            && self.selections.is_none() && self.evidence.is_none()
            && self.casts.is_empty()
            && members.len() == 1 && !members[0].recursive.get()
            && members[0].receiver.is_none() && members[0].local_loop.is_none()
            && members[0].clauses.is_empty();
        eprintln!("pre {} {} {}", plain as u8, schedule.independent() as u8, self.stored.active() as u8);
        self.decisions.reference_keys.borrow().len()
    } else { 0 };
    let result = source::component(self, &members, schedule, &mut buffers);
    if detail {
        let clean = !schedule.requested && schedule.frozen.is_empty() && schedule.invalid.is_none()
            && schedule.missing.is_none() && schedule.reentry.is_none() && matches!(schedule.blocker, retry::Missing::None)
            && !self.missed_slot.get() && keys == self.decisions.reference_keys.borrow().len();
        eprintln!("post {} {} {} {}", clean as u8, schedule.independent() as u8, matches!(result, Some(Ok(_))) as u8,
            self.missed_slot.get() as u8);
    }
    result
""")
before("if !self.edges[owner].contains(&to) {", """
if crate::ready_probe::trace() {
    eprintln!("wait {owner} {to} {}", (!self.edges[owner].contains(&to)) as u8);
}""")
before("if let Some(requests) = &mut self.discover {", emit("outside"))
before("if !schedule.changed {", emit("barrier"))
before("if schedule.preview.is_none()\n            && let Some(f) = group",
       emit("closed"))
edit("rows/source", "match recollect::collect(d, fs, schedule, graph)? {", """
let first = schedule.ids[&std::ptr::from_ref(fs[0])];
match crate::ready_probe::collect(first, fs.len(),
        || recollect::collect(d, fs, schedule, graph))? {""")
before("if schedule.transferring && !graph.can_record(d) {", """
if crate::ready_probe::trace() {
    eprintln!("portable {}", (graph.can_record(d)
        && schemes.iter().all(Scheme::closed_header)) as u8);
}""", "rows/source")
edit("rows/source", "Ok(Component::LocalLayouts) => {",
     "Ok(Component::LocalLayouts) => {" + emit("layout"))
before("let valid = handler::collected_body(d, &locals, g, dots, schedule, trial)?;", """
if crate::ready_probe::trace() {
    eprintln!("body {} {} {}", lexical.is_some() as u8, dots.len(),
        g.elements.iter().filter(|(_,sel,_)| sel.is_some()).count());
}""", "rows/source")
before("if lexical.is_none()\n        && let [f] = fs", """
if crate::ready_probe::trace() {
    eprintln!("trial {} {}", lexical.is_some() as u8,
        matches!(trial, recollect::Trial::Replaying) as u8);
}""", "rows/source")
before("if count == waiting.len() {", """
if crate::ready_probe::trace() && !waiting.is_empty() {
    eprintln!("optional {} {}", waiting.len(), (count == waiting.len()) as u8);
}""", "rows/defaults")
for which in ("call", "dot"):
    before(f"schedule.defer({which}.owner, Rc::as_ptr(&method));",
           emit("infix" if which == "call" else "dot"), "rows/source/handler")
before("self.reference_target(g, locals, owner, method, None, usize::from(!g.has_casts()))",
       emit("receiver"), "rows")

before("if self.elements.is_empty() || self.operators.len() >= pending {", """
if crate::ready_probe::trace() && self.elements.iter().any(|(_,sel,_)| sel.is_some()) {
    eprintln!("residual");
}""", "rows/graph")
