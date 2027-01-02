"""Install a single-thread study only in an unpacked Linux test archive."""
from pathlib import Path
import sys

root = Path(sys.argv[1]).resolve(strict=True)
assert not any((p/".git").exists() for p in (root,*root.parents))
here = Path(__file__).resolve().parent
script = root/"crates/yu-core/src/effect/nominal/syntax/script"
rows = script/"rows"
checkpoint = rows/"checkpoint"
bundled = checkpoint/"bundled"


def edit(p,old,new):
    s = p.read_text()
    assert s.count(old)==1,(p,old,s.count(old))
    p.write_text(s.replace(old,new))


def append(p,s):
    with p.open("a") as out:
        out.write("\n"+s+"\n")


(checkpoint/"study.rs").write_text((here/"study.rs").read_text())
append(rows/"checkpoint.rs","pub(super) mod study;")
append(script/"rows.rs","use checkpoint::study;\npub(super) use study::Slot as StudySlot;")
edit(script/"bindings.rs","pub inferred: std::cell::OnceCell<Arc<rows::Scheme>>",
     "pub inferred: rows::StudySlot")
path = checkpoint/"bundled.rs"
edit(path, "struct Saved {","struct Saved {\n    history: study::History,")
edit(path,"struct ProgramPass {","struct ProgramPass {\n    session: study::Session,")
edit(path,"            key: Context {","            session: Default::default(),\n            key: Context {")
edit(path,"        let current = owners(d);","        self.session.register(d, group);\n        let current = owners(d);")
edit(path,"Rc::new(Saved {","Rc::new(Saved {\n                            history: Default::default(),")
edit(bundled/"image.rs","    Some(Saved {","    Some(Saved {\n        history: Default::default(),")
edit(path, "            return pass.delayed.check(", """            if let Some(saved)=&pass.checked && saved.later.is_none() {
                return pass.session.check(&saved.history,d,group,waits,cut);
            }
            return pass.delayed.check(""")
edit(path, "            checked: Some(saved),","            checked: Some(saved),\n            session,")
edit(path, "            // Promote only after", """            session.publish(&saved.history);
            // Promote only after""")

# Keep the original schedule, including head tests and suspension handling.
edit(script/"rows.rs","                let solved = if suspend", """                let mut began=false;
                let solved = if suspend""")
edit(script/"rows.rs","                    source::component(self, &members, schedule, &mut buffers)", """                    if study::enter(self,group,component,schedule) {continue;}
                    began=study::recording();
                    source::component(self, &members, schedule, &mut buffers)""")
edit(script/"rows.rs","                if let Some(delayed) = schedule.delayed.as_mut() {", """                if began {study::leave(self,group,component,schedule);}
                if let Some(delayed) = schedule.delayed.as_mut() {""")
edit(rows/"source.rs","                    d.publish_plans(graph);", """                    if study::recording() && graph.can_record(d) {
                        let plans=d.record_plans(graph);
                        study::plans(plans);
                    } else {d.publish_plans(graph);}""")

# Record only identities, never retain initializer Arc handles during binding.
append(script/"weak.rs","impl Groups {pub(super) fn study_len(&self)->usize {self.positions.len()} }")
store=rows/"stored.rs"
edit(store,"pub(in super::super) struct Store {","""pub(in super::super) struct Store {
    pub(super) study_origins: Vec<(usize,Node,String)>,""")
edit(store,"        self.bindings.get(&value.stored_key()?)","""        let key=value.stored_key()?;
        let s=self.bindings.get(&key);
        study::stored(||study::Key::Binding(key),s);
        s""")
edit(store,"                self.bindings.insert(key, scheme.clone());","""                self.study_origins.push((key,node.clone(),"view".into()));
                self.bindings.insert(key, scheme.clone());""")
edit(store,"            self.bindings.insert(key, scheme);","""            if scheme.stored==Some(key) { self.study_origins.push((key,node.clone(),"function".into())); }
            self.bindings.insert(key, scheme);""")
append(store,"""
impl Store {
    pub(super) fn study_value(&self,key:&study::Key)->Option<&Arc<Scheme>> {
        match key {study::Key::Name(n)=>self.values.get(n), study::Key::Binding(k)=>self.bindings.get(k)}
    }
    pub(super) fn study_read(&self, key:&str)->Option<&Arc<Scheme>> {
        let s=self.values.get(key);
        study::stored(||study::Key::Name(key.to_owned()),s);
        s
    }
}
""")
for p in ["source.rs","source/local.rs","source/symbolic.rs"]:
    path=rows/p
    s=path.read_text()
    assert ".stored.values.get(" in s
    path.write_text(s.replace(".stored.values.get(", ".stored.study_read("))
for event,stmt,name in [
        ("cell","g.share_cell(root, &mut self.stored, &mut self.weak);",'"cell".into()'),
        ("binding","g.share_binding(port, &mut self.weak);",'format!("binding {name}")')]:
    edit(rows/"source.rs",stmt, """let start = self.weak.study_len();
            """+stmt+"""
            for key in start..self.weak.study_len() {
                self.stored.study_origins.push((key,item.clone(),"""+name+"""));
            }""")
edit(rows/"source.rs","                let mut split = weak", """                if let Some(key)=weak { self.stored.study_origins.push((key,item.clone(),"product".into())); }
                let mut split = weak""")
append(rows/"graph/shared.rs","""
impl Captures {
    pub(in super::super) fn study_count(&self, origins:&[(usize,Node,String)]) -> (usize,usize) {
        let mut yes=0;
        let mut no=0;
        for &(key,_) in self.roots.values.keys().chain(self.roots.tails.keys()) {
            if origins.iter().filter(|r|r.0==key).count()==1 { yes+=1; } else { no+=1; }
        }
        (yes,no)
    }
}
""")
append(rows/"graph/representations/transport.rs","""
impl Arguments {
    pub(in super::super::super) fn study_view(&self)->String {
        format!("{} {:?}", self.linked(), self.values)
    }
}
""")

# The columns of a dispatch table are filled on demand after publication.
# Compare its immutable source instead of the current state of the memo.
edit(rows/"graph/representations/symbolic.rs",
     "#[derive(Debug, Default)]\npub(super) struct Columns", """#[derive(Default)]
pub(super) struct Columns""")
append(rows/"graph/representations/symbolic.rs","""
impl std::fmt::Debug for Columns {
    fn fmt(&self,f:&mut std::fmt::Formatter<'_>)->std::fmt::Result {
        f.debug_struct("Columns").field("closed",&self.closed).finish()
    }
}
""")
# Only links in the new records are being reinstalled. Verified inputs
# already have their own original dispatch owners in the current driver.
append(rows/"graph/representations.rs","""
pub(in super::super) fn study_calls<'a>(
    outputs:impl Iterator<Item=&'a Arc<Scheme>>+Clone,
    inputs:impl Iterator<Item=&'a Arc<Scheme>>,
    plans:&Decisions,
)->bool {
    let bindings=outputs.clone().filter_map(|s|s.dispatch.as_deref())
        .chain(plans.lambdas.values().map(Arc::as_ref));
    let owners:rustc_hash::FxHashSet<_>=bindings.clone()
        .chain(inputs.filter_map(|s|s.dispatch.as_deref()))
        .map(|b|Arc::as_ptr(&b.cache)).collect();
    let held=|weak:&std::sync::Weak<Cache>| weak.strong_count()==0 || owners.contains(&weak.as_ptr());
    bindings.flat_map(|b|b.cache.calls.values())
        .chain(outputs.filter_map(|s|s.forwarding.as_deref())).all(|l|held(&l.callee))
        && plans.representation_calls.values().all(|a|held(&a.callee))
}
""")
