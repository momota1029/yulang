"""Apply to an isolated inference-binders archive only."""
from pathlib import Path
import shutil
import sys

root = Path(sys.argv[1]).resolve(strict=True)
assert not any((p / ".git").exists() for p in (root, *root.parents))
rows = root / "crates/yu-core/src/effect/nominal/syntax/script/rows"
study = rows / "checkpoint/study.rs"
shutil.copyfile(Path(__file__).with_name("boundary.rs"), study.with_suffix("") / "boundary.rs")


def replace(path, old, new, count=1):
    s = path.read_text()
    assert s.count(old) == count, (path, old, s.count(old))
    path.write_text(s.replace(old, new))


def append(path, extra):
    with path.open("a") as f:
        f.write("\n" + extra + "\n")


append(rows.parent.parent / "modules.rs", """
impl Link {
    pub(super) fn boundary_entry(&self)->Option<&Node>{
        if self.flat || !self.sources.is_empty(){return None;}
        self.entry.as_ref()
    }
    pub(super) fn boundary_slot(&self,key:&str)->bool{
        let Some(i)=key.strip_prefix('@').and_then(|s|s.parse::<usize>().ok()) else{return false};
        !self.flat && i<self.items.len() && !self.declares(0,i) && !self.projected.contains(&i)
            && itoa::Buffer::new().format(i)==&key[1..]
    }
    pub(super) fn boundary_plain(&self,item:&Node)->bool{
        let Some(head)=item.first_child().and_then(|h|h.first_child())
            .and_then(|p|p.first_child()) else{return false};
        !function(item) && head.kind()==K::IdentifierPattern && head.next_sibling().is_none()
            && head.first_token().is_some_and(|t|t.kind()==K::Identifier)
            && !item.descendants().any(|n|n.kind()==K::LambdaExpression)
    }
}""")
append(rows.parent / "weak.rs", """
impl Groups {
    pub(super) fn boundary_simple(&self)->bool {self.paths.is_empty()}
}""")
append(rows / "graph/shared.rs", """
impl Captures {
    pub(in super::super) fn boundary_safe(&self,n:usize)->bool {
        self.roots.tails.is_empty() && self.roots.values.keys()
            .chain(&self.roots.demanded).chain(&self.roots.heads).all(|(k,_)|*k<n)
    }
}""")
driver = rows.with_suffix(".rs")
append(driver, """
pub(super) fn boundary_linked(d:&Driver<'_>,k:&str,v:Option<&Data>){
    study::boundary::linked(d,k,v)
}
pub(super) fn boundary_path(position:Option<usize>,name:&str,head:&Node,tails:&[Node],v:&Check<Option<String>>){
    study::boundary::path(position,name,head,tails,v)
}
pub(super) fn boundary_query(i:Option<usize>,name:&str,site:&Node,v:&Check<Option<(&Data,Option<&str>)>>){
    study::boundary::query(i,name,site,v)
}""")
script = rows.parent.with_suffix(".rs")
sig = "let value = self.globals.get(key).or_else(|| self.bundled.imported(key));"
replace(script, sig, sig + "\n        rows::boundary_linked(self,key,value);")
sig = """    fn global_entry(
        &self,
        position: Option<usize>,
        name: &str,
        site: &Node,
    ) -> Check<Option<(&Data, Option<&str>)>> {"""
replace(script, sig, sig + """
        let result=self.boundary_global_entry(position,name,site);
        rows::boundary_query(position,name,site,&result);
        result
    }
""" + sig.replace("fn global_entry", "fn boundary_global_entry"))
sig="""    pub(super) fn linked_path_key(
        &self,
        position: Option<usize>,
        name: &str,
        head: &Node,
        tails: &[Node],
    ) -> Check<Option<String>> {"""
replace(rows.parent / "linked.rs", sig, sig + """
        let result=self.boundary_path_key(position,name,head,tails);
        rows::boundary_path(position,name,head,tails,&result);
        result
    }
""" + sig.replace("pub(super) fn linked_path_key","fn boundary_path_key"))
stored = rows / "stored.rs"
for which, action in (("value","touch(slot.0)"),("tail","reject()")):
    sig = f"fn shared_{which}(&mut self, slot: Slot) -> Id {{"
    replace(stored, sig, sig + " study::boundary::" + action + ";")
replace(stored, ".or_else(|| self.values.get(key))",
        ".or_else(|| {study::boundary::reject(); self.values.get(key)})")
sig = "let Data::Cell(cell) = value else { return None };"
replace(rows / "source/cells.rs", sig, sig+" super::super::checkpoint::study::boundary::reject();")

append(study, "pub(in super::super) mod boundary;")
replace(study,"struct Observations {","struct Observations {\n    boundary: Option<Box<boundary::Footprint>>,")
replace(study,"pub(super) struct Step {","pub(super) struct Step {\n    domain: Option<boundary::Domain>,")
replace(study,"struct Frame {","struct Frame {\n    partial:bool,\n    inspect:bool,")
replace(study,"if audit() {\n                    frame.current.descriptions", """boundary::observe(frame,value);
                if audit() || frame.inspect {
                    frame.current.descriptions""")
replace(study,"""            frame
                .as_mut()
                .unwrap()
                .current
                .stored""","""            let frame=frame.as_mut().unwrap();
            boundary::observe(frame,value);
            frame.current.stored""")
replace(study,"        let step = Step {","""        let domain=if cut.is_none() && delta() && binders::extended() && boundary::enabled() {
            let result=boundary::domain(d);
            if trace() {
                eprintln!("domain {} {} {} {}", self.step,result.as_ref().err().copied().unwrap_or(0),
                    d.weak.study_len(),origins.len());
            }
            result.ok()
        } else {None};
        if domain.is_some() && let Some(f)=d.bundled.imported("std::data::list::map_fold").and_then(Data::row_definition)
            && !self.index.addresses.contains_key(&std::ptr::from_ref(&f.inferred))
            && !self.index.declarations.contains_key(&f.body) {
            Rc::make_mut(&mut self.index).register(f);
        }
        let step = Step {
            domain,""")
replace(study,"        if previous.is_some() && !accept {","""        let partial=cut.is_none() && checks.is_some_and(|xs|bits(&xs)==23)
            && boundary::permit(&step,prior.unwrap(),previous.as_ref().unwrap(),d);
        if trace() && cut.is_none(){
            eprintln!("terminal {} {} {} {}",self.step,previous.is_some() as u8,accept as u8,partial as u8);
        }
        if partial {self.stopped=true;}
        if previous.is_some() && !accept && !partial {""")
replace(study,"            accept,\n            active: false,", """            accept: accept || partial,
            partial,
            inspect: cut.is_none() && boundary::inspect(),
            active: false,""")
replace(study,"        READING.set(false);","        READING.set(false); boundary::track(false);")
replace(study,"        for (k, v) in &self.seen.stored {", """        if frame.partial {
            let reason=boundary::guard(self,frame,d);
            if reason!=0 {return reason;}
        }
        for (k, v) in &self.seen.stored {""")
replace(study,"        let added = prior.map_or", """        if trace() && frame.partial {
            eprintln!("trial {} {} {reason} {}",frame.number,frame.step.answers.len(),
                prior.is_some_and(|a|a.eligible) as u8);
        }
        let added = prior.map_or""")
replace(study,"&& !audit() && !witness {","&& !audit() && !witness && !frame.inspect {",2)
replace(study,"            a.install_keys(frame,d);","""            if trace() && frame.partial {
                eprintln!("restored {} {}",frame.number,frame.step.answers.len());
            }
            a.install_keys(frame,d);""")
replace(study,"        READING.set(true);","""        if frame.step.domain.is_some(){
            frame.current.boundary=Some(Box::default());
            boundary::track(true);
        }
        READING.set(true);""")
replace(study,"    if !READING.replace(false) {","    boundary::track(false);\n    if !READING.replace(false) {")
replace(study,"            if !audit() {","            if !audit() && !frame.inspect {")
replace(study,"        if audit()\n            && let (Some(old)", "        if (audit() || frame.inspect)\n            && let (Some(old)")
replace(study,"            compare(old, current);","""            if frame.partial {
                let (names,miss,paths)=old.seen.boundary.as_ref().unwrap().counts();
                eprintln!("footprint {} {} {} {names} {miss} {paths}",frame.number,frame.step.answers.len(),
                    (old.seen.boundary==current.seen.boundary) as u8);
                let good=old.assigned==current.assigned && old.limit==current.limit &&
                    old.eligible==current.eligible && old.initial==current.initial &&
                    prefix::frontier::exact(&d.decisions.reference_keys,
                        &frame.previous.as_ref().unwrap().tables.as_ref().unwrap().keys,current.limit,current.limit);
                eprintln!("checked {} {} {} {}",frame.number,frame.step.answers.len(),old.eligible as u8,good as u8);
            }
            compare(old, current);""")
