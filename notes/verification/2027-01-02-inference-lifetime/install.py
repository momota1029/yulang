"""Instrument only a disposable, already patched boundary archive."""
from pathlib import Path
import shutil
import sys

src=Path(sys.argv[1]).resolve(strict=True)/"crates/yu-core/src"
assert not any((p/".git").exists() for p in (src,*src.parents))
here=Path(__file__).resolve().parent
script=src/"effect/nominal/syntax/script"
main=script.with_suffix(".rs")
rows=script/"rows"
driver=rows.with_suffix(".rs")
cp=rows/"checkpoint"
study=cp/"study.rs"
saved=cp/"bundled.rs"
source=rows/"source.rs"

def sub(path,old,new,amount=1):
    s=path.read_text()
    assert s.count(old)==amount,(path,old,s.count(old))
    path.write_text(s.replace(old,new))

def extend(path,text):
    with path.open("a") as f:
        f.write("\n"+text+"\n")

def marker(axis,name):
    return f"let _profile_{axis.lower()}=crate::lifetime::{axis.lower()}(crate::lifetime::{axis}::{name});"

def before(path,anchor,axis,name,amount=1):
    sub(path,anchor,marker(axis,name)+"\n"+anchor,amount)

def after(path,anchor,axis,name):
    sub(path,anchor,anchor+"\n"+marker(axis,name))

def function(path,name,axis,label):
    sig="fn "+name+"("
    # Insert after the signature even if other functions have an identical body.
    text=path.read_text()
    assert text.count(sig)==1,(path,sig,text.count(sig))
    start=text.index(sig)
    end=text.index("{",start)+1
    after(path,text[start:end],axis,label)

extend(src/"lib.rs","pub mod lifetime;")
shutil.copyfile(here/"lifetime.rs",src/"lifetime.rs")
extend(study,(here/"book.rs").read_text())
sub(cp/"study/boundary.rs","    root: Node,","    pub(super) root: Node,")
extend(saved,"pub mod cache_probe;")
shutil.copyfile(here/"cache.rs",cp/"bundled/cache_probe.rs")
for path, child in [(cp.with_suffix(".rs"),"bundled"),(driver,"checkpoint"),(main,"rows")]:
    extend(path,"pub use "+child+"::cache_probe;")

# Function scope guards restore the caller's entire context on a nested compile.
function(main,"check_at","Zone","Surface")
before(main,"let link = self.link_script(&surface, file, false, None, None)?;\n        let mut report = Vec::new();","Zone","Link")
before(main,"let warnings = self.check_linked(\n            surface,\n            &link,","Zone","Release")
function(main,"compile_body","Zone","Prepare")
for anchor,label in [
    ("let (mut headers, has_initializers) = d.linked_headers(","Headers"),
    ("let mut frontier = if has_initializers","Statements"),
    ("inspection\n                .check(&mut d, &statements","Inspection"),
    ("let value = d\n                    .with_annotations(|d| d.expr(&mut Env::at(position), item))","Expression"),
    ("let mut env = Env::at(position);\n                d.with_annotations","Binding"),
    ("rows::ProgramPass::seal(programs.as_mut(), &d);","Methods"),
    ("let mut flow = d.resolve_ports(&root)?;","Ports"),
    ("d.finish_stored(&root, &public)?;","Final"),
    ("// A script that used every method","Report"),
    ("drop(d.list_links);","Release"),
    ("let links = crate::recursive::branch::Links {","Branch"),
    ("rows::ProgramPass::publish(programs);\n                    #[cfg(not(target_family = \"wasm\"))]\n                    cache::Functions::publish(imported);\n                    return Ok(None);","Publish"),
]:
    before(main,anchor,"Zone",label,2 if label=="Publish" else 1)
# Do not charge ordinary statements or automatic destruction to inspection.
after(main,".check(&mut d, &statements, i, &public, revision.as_deref_mut())\n                .map_err(|e| d.locate(item, e))?;","Zone","Statements")
sub(main,"cache::Functions::publish(imported);\n                    return Ok(None);",
    "cache::Functions::publish(imported);\n                    "+marker("Zone","Release")+"\n                    return Ok(None);",2)
sub(saved,"        if let Some(pass) = pass {\n            if let Some(saved)=&pass.checked", """        let _profile_zone=crate::lifetime::zone(if cut.is_some(){
            crate::lifetime::Zone::Cut
        } else {crate::lifetime::Zone::Tail});
        if let Some(pass) = pass {
            if let Some(saved)=&pass.checked""")
# ProgramPass::check wraps the first solve, including prefix lookup.
function(saved,"check","Task","Prefix")
function(driver,"solve_with","Task","Schedule")
before(study,"let index = Rc::make_mut(&mut self.index);","Task","Index")
function(study,"check","Task","Compare")
function(study,"leave","Task","Record")
before(study,"a.install_keys(frame,d);","Task","Restore")
sub(study,"    schedule: &Schedule,\n) -> bool {\n    assert!(!READING", """    schedule: &Schedule,
    kind: &mut crate::lifetime::Task,
) -> bool {
    assert!(!READING""")
function(study,"enter","Task","Guard")
after_anchor="let prior = frame.old();"
sub(study,after_anchor,after_anchor+"""
        use crate::lifetime::Task;
        *kind=if frame.previous.is_none() {Task::First}
            else if prior.is_none(){Task::Hole}else{Task::Refused};""")
sub(driver,"let mut began=false;", """let mut began=false;
                let mut kind=crate::lifetime::Task::Regular;
                let mut window=None;""")
sub(driver,"if study::enter(self,group,component,schedule) {continue;}", """if study::enter(self,group,component,schedule,&mut kind) {continue;}
                    window=Some(crate::lifetime::task(kind));""")
sub(driver,"if began {study::leave(self,group,component,schedule);}", """if let Some(t)=window {
                    if kind==crate::lifetime::Task::Hole {
                        t.outcome(members[0].inferred.get().is_some(),self.missed_slot.get(),schedule.waiting);
                    }
                    drop(t);
                }
                if began {study::leave(self,group,component,schedule);}""")

function(source,"solve_component","Part","Head")
before(source,"for (f, (params, result, now, root, defaults, _)) in fs.iter().zip(&bodies)","Part","Body")
before(source,"let valid = handler::collected_body(","Part","Select")
before(source,"// Save the producers before SCC collapse","Part","Export")
function(source,"check_expression_once","Part","Body")
before(source,"let valid = if self.sleeping.is_empty() {","Part","Select")
before(source,"if schedule.collect_methods(&mut self.sleeping, requests)","Part","Export")
function(rows/"source/handler.rs","solve_in","Part","Select")
function(rows/"defaults.rs","solve_from","Part","Defaults")
function(rows/"graph.rs","solve_inner","Part","Inner")
stored=rows/"stored.rs"
function(stored,"solve","Task","Store")
before(stored,"let mut resolved = Resolved::new();","Part","Open")
before(stored,"match g.solve_captured(d) {","Part","Select")
before(stored,"g.check_limits(site)?;","Part","Close")
function(script/"apply.rs","expand_call","Part","Expand")
function(rows/"source/local.rs","local_functions","Part","Local")
