"""Add the online checks to a disposable archive with inference-retain installed."""
from pathlib import Path
import shutil
import sys

root = Path(sys.argv[1]).resolve(strict=True)
assert not any((p / ".git").exists() for p in (root, *root.parents))
here = Path(__file__).resolve().parent
study = root / "crates/yu-core/src/effect/nominal/syntax/script/rows/checkpoint/study.rs"
s = study.read_text()


def edit(old, new):
    global s
    assert s.count(old) == 1, (old, s.count(old))
    s = s.replace(old, new)


for name in ("progress.rs", "signal.rs", "guard.rs"):
    shutil.copyfile(here / name, study.with_suffix("") / name)
edit("mod owners;", "mod owners;\nmod progress;\nmod signal;\nmod guard;")
edit("        self.0.set(s)", """        self.0.set(s)?;
        signal::published(self, self.0.get().unwrap());
        Ok(())""")
edit("struct Answer {", "struct Answer {\n    checked_locals: Cell<usize>,")
edit("            Some(Answer {", """            Some(Answer {
                checked_locals: Cell::new(usize::MAX),""")
edit("pub(super) struct Book {", """pub(super) struct Book {
    plan: std::cell::OnceCell<signal::Plan>,""")
edit("Book { steps: self.staged,", "Book { plan: Default::default(), steps: self.staged,")
edit("pub(super) struct Session {", """pub(super) struct Session {
    subscription: Option<signal::Subscription>,""")
edit("        let index = Rc::make_mut(&mut self.index);", """        self.subscription = None;
        let index = Rc::make_mut(&mut self.index);""")
edit("struct Frame {", "struct Frame {\n    listener: Option<Rc<signal::Pass>>,")
edit("        FRAME.set(Some(Frame {", """        let listener = signal::Subscription::open(&mut self.subscription, &self.index, previous.as_ref());
        FRAME.set(Some(Frame {
            listener,""")
# Never leave a listener on the slow path after a cut or visit disagreement.
assert s.count("self.stopped = true;") == 3
s = s.replace("self.stopped = true;", "self.stopped = true; self.subscription = None;")
i = s.index("        for read in &self.seen.reads {", s.index("    fn guard("))
j = s.index("        for (k, v) in &self.seen.stored", i)
s = s[:i] + """        if let Err((reason,_)) = self.read_check(frame) {
            return reason;
        }
""" + s[j:]
i = s.index("        let p = &self.changes;", s.index("    fn guard("))
j = s.index("            return 7;", i)
s = s[:i] + """        if !self.calls_checked(frame) {
""" + s[j:]
study.write_text(s)
