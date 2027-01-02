"""Apply the earlier archive experiment, then add the incremental mode."""
from pathlib import Path
import shutil
import subprocess
import sys

root = Path(sys.argv[1]).resolve(strict=True)
assert not any((p/".git").exists() for p in (root,*root.parents))
here = Path(__file__).resolve().parent
prior = here.parent/"2027-01-02-inference-cuts"
subprocess.run([sys.executable, "-B", prior/"observe.py", root], check=True)
script = root/"crates/yu-core/src/effect/nominal/syntax/script"
rows = script/"rows"
checkpoint = rows/"checkpoint"
study = checkpoint/"study.rs"


def edit(p, old, new):
    s = p.read_text()
    assert s.count(old)==1, (p,old)
    p.write_text(s.replace(old,new))


def block(p, start, stop, new):
    s = p.read_text()
    edit(p, s[s.index(start):s.index(stop,s.index(start))], new)


# A mutable map can no longer escape without invalidating the version.
shutil.copyfile(here/"prefix.rs", rows/"prefix.rs")
edit(script/"rows.rs","mod checkpoint;", "mod checkpoint;\nmod prefix;")
edit(script/"rows.rs","reference_keys: std::cell::RefCell<HashMap<Node, u64>>",
     "reference_keys: prefix::Keys<Node>")
block(rows/"source/cells.rs","        let parent = {\n            let mut keys = self.d.decisions.reference_keys",
      "        let effect =", "        let parent = self.d.decisions.reference_keys.bind(head);\n")
edit(checkpoint/"programs.rs",
     "reference_keys.borrow_mut().extend(from.reference_keys.borrow().iter().map(|(k, v)| (k.clone(), *v)));",
     "reference_keys.merge(&from.reference_keys);")
edit(checkpoint/"bundled/image/sites.rs",
     "reference_keys: RefCell::new(self.references.iter().map(|(n,v)| Some((n.read(key)?, *v))).collect::<Option<_>>()?),",
     "reference_keys: RefCell::new(self.references.iter().map(|(n,v)| Some((n.read(key)?, *v))).collect::<Option<HashMap<_,_>>>()?).into(),")
edit(rows/"stored.rs", "study_origins: Vec<(usize,Node,String)>",
     "study_origins: prefix::Origins<(usize,Node,String)>")

# Compare only the two histories differently. The other guards, single
# component replay, fallback, and promotion on success remain unchanged.
edit(study, 'matches!(x.as_str(), "audit" | "guard")','matches!(x.as_str(), "audit" | "guard" | "delta" | "verify")')
edit(study, "fn trace() -> bool", '''fn delta() -> bool {
    MODE.with(|x| matches!(x.as_str(), "delta" | "verify"))
}
fn verify() -> bool {
    MODE.with(|x| x == "verify")
}
fn trace() -> bool''')
edit(study,"    staged: Vec<Step>,",'''    staged: Vec<Step>,
    cursor: prefix::Cursor,
    sealed: Option<Tables>,''')
edit(study,"pub(super) type History = RefCell<Option<Rc<Vec<Step>>>>;",'''type Tables = prefix::Tables<Node,(usize,Node,String)>;
pub(super) type History = RefCell<Option<Rc<Book>>>;
pub(super) struct Book {
    steps: Vec<Step>,
    tables: Option<Tables>,
}
impl std::ops::Deref for Book {
    type Target = [Step];
    fn deref(&self) -> &[Step] { &self.steps }
}''')
edit(study,"    previous: Option<Rc<Vec<Step>>>,","    previous: Option<Rc<Book>>,")
edit(study,"    refs: Vec<Node>,","    end: prefix::End,\n    refs: Vec<Node>,")
edit(study,"    pub(super) fn publish(self,",'''    pub(super) fn seal(&mut self, d: &Driver<'_>) {
        if !delta() || self.staged.is_empty() { return; }
        self.sealed = self.cursor.seal(&d.decisions.reference_keys,&d.stored.study_origins);
        if verify() && let Some(t) = &self.sealed {
            for step in &self.staged {
                assert!(step.refs == t.keys[..step.end.keys]);
                assert!(step.origins == t.origins[..step.end.origins]);
            }
        }
        if trace() {
            if let Some(t) = &self.sealed {
                eprintln!("sealed {} {} {}", self.staged.len(), t.keys.len(), t.origins.len());
            } else {
                eprintln!("discard");
            }
        }
    }

    pub(super) fn publish(self,''')
edit(study,"history.replace(Some(Rc::new(self.staged)));",'''if delta() && self.sealed.is_none() { return; }
            history.replace(Some(Rc::new(Book { steps: self.staged, tables: self.sealed })));''')
block(study, "        let mut refs: Vec<_> =", "        let step = Step {",'''        let keys = &d.decisions.reference_keys;
        let origins = &d.stored.study_origins;
        let end = prefix::End::now(keys, origins);
        let from = if delta() {
            self.cursor.advance(keys, origins, end)
        } else {
            prefix::End::default()
        };
        // verify retains both representations. Never enable it when timing.
        let full = !delta() || verify();
        let refs = if full {
            let mut refs: Vec<_> = keys.borrow().iter()
                .map(|(n,v)|(u64::MAX - *v,n.clone())).collect();
            refs.sort_unstable_by_key(|x|x.0);
            assert!(refs.iter().enumerate().all(|(i,(n,_))|i as u64 == *n));
            refs.into_iter().map(|(_,n)|n).collect()
        } else {Vec::new()};
''')
edit(study,'''            refs: refs.into_iter().map(|(_, n)| n).collect(),
            origins: d.stored.study_origins.clone(),''','''            end, refs,
            origins: if full {origins.to_vec()} else {Vec::new()},''')
block(study, "        let checks = prior.map", "        let accept = checks",'''        let checks = prior.map(|p| {
            let same = || [p.refs == step.refs, p.origins == step.origins];
            let [r,o] = if delta() {
                let saved = previous.as_ref().unwrap().tables.as_ref().unwrap();
                let result = saved.compare(from,p.end,keys,origins);
                if verify() { assert_eq!(result,same()); }
                result
            } else {same()};
            [p.cut == step.cut,p.group == step.group,r,o,p.flags == step.flags]
        });
        if trace() && delta() {
            eprintln!("suffix {} {} {} {}",from.keys, from.origins,
                prior.map_or(0,|p|p.end.keys),prior.map_or(0,|p|p.end.origins));
        }
''')
edit(study,"                step.refs.len(),\n                step.origins.len(),",
     "                end.keys,\n                end.origins,")
edit(study, "            if trace()\n                && let Some(old) = prior",
     "            if trace() && full\n                && let Some(old) = prior")
edit(checkpoint/"bundled.rs","    pub(in super::super::super) fn publish(pass:",
     """    pub(in super::super::super) fn seal(pass: Option<&mut Self>, d: &Driver<'_>) {
        if let Some(pass) = pass { pass.session.seal(d); }
    }

    pub(in super::super::super) fn publish(pass:""")
edit(script.with_suffix(".rs"), "        // Calls check the open body before specialization.",
     "        rows::ProgramPass::seal(programs.as_mut(), &d);\n        // Calls check the open body before specialization.")
