"""Move scratch out of retained answers, keep all visit indices and owners."""
from pathlib import Path
import shutil
import sys

root=Path(sys.argv[1]).resolve(strict=True)
assert not any((p/".git").exists() for p in (root,*root.parents))
here=Path(__file__).resolve().parent
rows=root/"crates/yu-core/src/effect/nominal/syntax/script/rows"
study=rows/"checkpoint/study.rs"
parts=study.with_suffix("")
profile=parts/"profile.rs"


def change(p,old,new,n=1):
    s=p.read_text()
    assert s.count(old)==n,(p,old,s.count(old))
    p.write_text(s.replace(old,new))


for name in ("log.rs","owners.rs"):
    shutil.copyfile(here/name, parts/name)
change(study,"mod profile;","mod profile;\nmod log;\nmod owners;")
# Only one observation is being assembled at any instant.
change(study,"    plans: Option<Decisions>,\n","")
change(study,"    current: Observations,", """    current: Observations,
    pending: Option<Decisions>,
    next: usize,""")
change(study,"            current: Observations::default(),","""            current: Observations::default(),
            pending: None, next: 0,""")
change(study,".current.plans.replace(d)",".pending.replace(d)")
change(study,"seen.plans.take()", "frame.pending.take()")
# Freeze the sparse sequence on the first pass. During replay, record(None)
# only advances the position. It does not allocate or replace any answer.
change(study,"answers: Vec<Option<Answer>>", "answers: log::Log<Answer>")
change(study,"answers: Vec::new()", "answers: log::Log::new()")
change(study,"        let frame = FRAME.take().unwrap();","        let mut frame = FRAME.take().unwrap();")
change(study,"            self.staged.push(frame.step);","""            frame.step.answers.seal();
            self.staged.push(frame.step);""")
change(study,"""            .get(self.step.answers.len())?
            .as_ref()""","""            .lookup(self.step.answers.len(),self.next)
    }
    fn advance(&mut self, answer:Option<Answer>) {
        if self.previous.is_some() {
            self.next += usize::from(self.old().is_some());
            self.step.answers.record(None);
        } else {
            self.step.answers.record(answer);
        }""")
change(study,"frame.step.answers.push(None);","frame.advance(None);",2)
change(study,"frame.step.answers.push(answer);","frame.advance(answer);")
# Preserve Weak handles even on a permanent rejection. The string descriptions
# in stored own no identity. These alone may be discarded after a static veto.
change(study,"            Some(Answer {","""            if !audit() {
                seen.reads.shrink_to_fit();
                if !eligible {
                    seen.stored = Map::default();
                } else {
                    for text in seen.stored.values_mut().flatten() {
                        text.shrink_to_fit();
                    }
                }
            }
            Some(Answer {""")
# Side channel for a separate pass with both complete and suffix comparisons.
change(study,"        let prior = previous.as_ref().and_then(|p| p.get(self.step));","""        if trace() && verify() && self.step == 0 && let Some(book)=&previous {
            owners::dump(book, d);
        }
        let prior = previous.as_ref().and_then(|p| p.get(self.step));""")
change(study,"        if trace() && prior.is_some() {","""        if trace() && prior.is_some() {
            if verify() {eprintln!("choice {} {} {reason}",frame.number,frame.step.answers.len());}""")
with (rows/"graph/representations.rs").open("a") as f:
    f.write("\n"+(here/"edges.rs").read_text())
change(profile,"v.iter().flatten()", "v.items().iter().map(|(_,v)|v)")
change(profile,"step.answers.iter_mut().flatten()", "step.answers.values_mut()")
change(profile,"size_of::<Option<Answer>>()", "size_of::<(usize,Answer)>()")
# Explanations exist only when replaying for inspection. Do not reserve a
# string in every ordinary read. Keep the same comparison in audit mode.
change(study, '                    description: audit().then(|| format!("{value:?}")),\n','')
change(study, '    description: Option<String>,\n','')
change(study, '    reads: Vec<Read>,', '    reads: Vec<Read>,\n    descriptions: Vec<String>,')
change(study, '                frame.current.reads.push(Read {','''                if audit() {
                    frame.current.descriptions.push(format!("{value:?}"));
                }
                frame.current.reads.push(Read {''')
change(study, ' && x.description == y.description','')
change(study, '    let inputs = a.reads.len() == b.reads.len()', '''    let inputs = a.reads.len() == b.reads.len()
        && a.descriptions == b.descriptions''')
