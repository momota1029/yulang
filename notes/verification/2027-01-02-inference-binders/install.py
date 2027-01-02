"""Instrument only a disposable copy of inference-retain."""
from pathlib import Path
import shutil
import sys

root = Path(sys.argv[1]).resolve(strict=True)
assert not any((p / ".git").exists() for p in (root, *root.parents))
here = Path(__file__).resolve().parent
rows = root / "crates/yu-core/src/effect/nominal/syntax/script/rows"
study = rows / "checkpoint/study.rs"
shutil.copyfile(here / "binders.rs", study.with_suffix("") / "binders.rs")
(rows / "prefix").mkdir()
shutil.copyfile(here / "frontier.rs", rows / "prefix/frontier.rs")
with (rows / "prefix.rs").open("a") as f:
    f.write("\npub mod frontier;\n")
cells = rows / "source/cells.rs"
source = cells.read_text()
old = "self.d.decisions.reference_keys.bind(head)"
assert source.count(old) == 1
cells.write_text(source.replace(old, "super::super::checkpoint::study::binders::bind(&self.d.decisions.reference_keys,head)"))
s = study.read_text()


def edit(old, new):
    global s
    assert s.count(old) == 1, (old, s.count(old))
    s = s.replace(old, new)


edit("mod owners;", "mod owners;\npub(in super::super) mod binders;")
edit("    assigned: usize,", "    assigned: usize,\n    limit: usize,")
edit("                assigned: frame.before,", "                assigned: frame.before,\n                limit,")
edit("    before: usize,", """    before: usize,
    frontier: prefix::frontier::Frontier,
    writes: binders::Writes,
    witness: bool,""")
edit("            before: 0,", """            before: 0,
            frontier: prefix::frontier::Frontier::at_cut(keys),
            writes: Default::default(),
            witness: false,""")
# Cursor::seal normally snapshots the last pre-solve cut. New ranges
# include additions made *inside* that cut as well.
edit("        self.sealed = self.cursor.seal", """        if binders::extended() {
            let keys=&d.decisions.reference_keys;
            let origins=&d.stored.study_origins;
            self.cursor.advance(keys,origins,prefix::End::now(keys,origins));
        }
        self.sealed = self.cursor.seal""")
edit("if d.decisions.reference_keys.borrow().len() != self.assigned {",
     "if !self.allowed(frame,d) {")
edit("""        if reason == 0 && !audit() {
            let p = &prior.unwrap().changes;""", """        let added = prior.map_or(0,|a|a.limit-a.assigned);
        let witness=reason==0 && added>0 && binders::witness();
        if trace() && prior.is_some() {
            eprintln!("attempt {} {} {} {} {}",frame.number,frame.step.answers.len(),
                prior.unwrap().assigned,added,reason);
        }
        if reason == 0 && !audit() && !witness {
            let a=prior.unwrap();
            a.install_keys(frame,d);
            let p = &a.changes;""")
edit("        if frame.previous.is_some() && !audit() {", """        if frame.previous.is_some() && !audit() && !witness {""")
edit("        frame.initial = signals(schedule);", """        frame.writes.clear();
        frame.witness=witness;
        frame.initial = signals(schedule);""")
i = s.index("            let eligible = frame.initial")
j = s.index("            if trace()", i)
s = s[:i] + """            let limit=d.decisions.reference_keys.borrow().len();
            let veto=bits(&[
                frame.initial.is_none(), frame.initial != signals(schedule), d.missed_slot.get(),
                f.recursive.get(), f.receiver.is_some(), f.local_loop.is_some(),
                !f.clauses.is_empty(), s.saved.is_some(), s.stored.is_some(),
                !s.weak_names.is_empty(), missing!=0,
            ]);
            let clean=plans.reference_keys.borrow().is_empty();
            let valid=(binders::extended() || trace()) && frame.writes.valid(frame,d,&f.body,limit);
            let eligible=veto==0 && (frame.before==limit ||
                (binders::append() && limit>frame.before && clean && valid));
            if trace() {
                eprintln!("writes {} {} {} {limit} {veto} {} {} {}",frame.number,frame.step.answers.len(),
                    frame.before, clean as u8,valid as u8,frame.writes.events_len());
            }
""" + s[j:]
edit("        frame.advance(answer);", """        if frame.witness {
            frame.old().unwrap().compare_writes(frame,d,answer.as_ref());
            frame.witness=false;
        }
        frame.advance(answer);""")
s = s.replace("a.limit-a.assigned", "a.limit.saturating_sub(a.assigned)")
study.write_text(s)
