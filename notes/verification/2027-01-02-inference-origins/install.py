"""Trace or time final solves in a disposable inference-binders archive."""
from pathlib import Path
import shutil
import sys

root = Path(sys.argv[1]).resolve(strict=True)
assert not any((p / ".git").exists() for p in (root, *root.parents))
rows = root / "crates/yu-core/src/effect/nominal/syntax/script/rows"
study = rows / "checkpoint/study.rs"
shutil.copyfile(Path(__file__).with_name("probe.rs"), study.with_suffix("") / "probe.rs")


def replace(path, old, new):
    s = path.read_text()
    assert s.count(old) == 1, (path, old)
    path.write_text(s.replace(old, new))


def append(path, extra):
    with path.open("a") as f:
        f.write("\n" + extra + "\n")


append(study, "pub(in super::super) mod probe;")
replace(study, "let value = self.0.get();", """let value = self.0.get();
        probe::slot(self,value);""")
replace(study, "if READING.get() {\n        FRAME.with_borrow_mut", """if READING.get() || probe::active() {
        let key=key();
        probe::lookup(&key,value);
        if !READING.get() {return;}
        FRAME.with_borrow_mut""")
replace(study, ".entry(key())", ".entry(key)")
marker = "let accept = checks.is_some_and(|xs| xs.into_iter().all(|x| x));"
replace(study, marker, marker + """
        let _tail = if cut.is_none() && delta() && binders::extended() {
            probe::begin(d,group,&self.index,self.step,previous.as_ref(),checks.map_or(0,|xs|bits(&xs)))
        } else { None };""")
driver = rows.with_suffix(".rs")
replace(driver, "let mut began=false;", "let mut began=false; let mut measured=false;")
replace(driver, "began=study::recording();", """began=study::recording();
                    measured=study::probe::enter(self,group,component,schedule);""")
replace(driver, "if began {study::leave(self,group,component,schedule);}", """if measured {study::probe::leave(group,component);}
                if began {study::leave(self,group,component,schedule);}""")
stored = rows / "stored.rs"
for name in ("value", "tail"):
    sig = f"fn shared_{name}(&mut self, slot: Slot) -> Id {{"
    replace(stored, sig, sig + f' study::probe::share("{name}",slot);')
replace(stored, "let key=value.stored_key()?;", """let Some(key)=value.stored_key() else {
            if study::probe::active() {eprintln!("op unkeyed");}
            return None;
        };""")
replace(stored, ".or_else(|| self.values.get(key))", """.or_else(|| {
                let s=self.values.get(key);
                if study::probe::active() {study::probe::lookup(&study::Key::Name(key.to_owned()),s);}
                s
            })""")
cells = rows / "source/cells.rs"
replace(cells, "} = cell.single_storage(site)?;", """} = {
            use super::super::checkpoint::study::probe;
            let item=cell.single_storage(site);
            if probe::active() && item.is_none() {eprintln!("op no-cell");}
            item?
        };
        if super::super::checkpoint::study::probe::active() {
            super::super::checkpoint::study::probe::cell(self.d,origin,projection.is_some(),
                self.d.stored.cell_items.get(origin).map(|(slot,_)|*slot));
        }""")
append(rows / "graph/shared.rs", """
impl Captures {
    pub(in super::super) fn probe_roots(&self, prefix:&str) {
        for (name, slots) in [("value",&self.roots.values),("tail",&self.roots.tails)] {
            for (key,slot) in slots.keys() { eprintln!("op {prefix}-{name} {key} {slot}"); }
        }
        for (name, slots) in [("demand",&self.roots.demanded),("head",&self.roots.heads)] {
            for (key,slot) in slots { eprintln!("op {prefix}-{name} {key} {slot}"); }
        }
    }
}""")
append(rows.parent / "weak.rs", """
impl Groups {
    pub(super) fn probe_paths(&self) {
        for ((k,path),v) in &self.paths {
            let what=match path {
                Projection::Argument=>"arg".into(),
                Projection::Result=>"res".into(),
                Projection::Item(a,b)=>format!("item-{a}-{b}"),
                Projection::Field(t,n)=>format!("field-{t:?}-{n:?}"),
            };
            eprintln!("op path {k} {v} {what}");
        }
    }
}""")
append(driver, """
pub(super) fn probe_name(kind:&str,name:&str,v:Option<&Data>,key:Option<&str>) {
    if study::probe::active() {
        eprintln!("op name {kind} {name:?} {} {key:?}",v.is_some() as u8);
    }
}""")
script = rows.parent.with_suffix(".rs")
sig = "let value = self.globals.get(key).or_else(|| self.bundled.imported(key));"
replace(script, sig, sig + '\n        rows::probe_name("linked",key,value,None);')
sig = """    fn global_entry(
        &self,
        position: Option<usize>,
        name: &str,
        site: &Node,
    ) -> Check<Option<(&Data, Option<&str>)>> {"""
replace(script, sig, sig + """
        let result=self.probed_global_entry(position,name,site);
        let got=result.as_ref().ok().copied().flatten();
        rows::probe_name(if result.is_err() {"error"} else {"global"},name,
            got.map(|t|t.0),got.and_then(|t|t.1));
        result
    }
""" + sig.replace("fn global_entry", "fn probed_global_entry"))
