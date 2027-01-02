"""Use only on the private archive with the existing label observer installed."""

import shutil
import sys
from pathlib import Path

here = Path(__file__).resolve().parent
root = Path(sys.argv[1]).resolve(strict=True)
assert not any((p / ".git").exists() for p in (root, *root.parents))
s = root / "crates/yu-core/src/effect/nominal/syntax/script"
pilot = "crate::effect::nominal::syntax::script::relocate::audit::pilot::"


def sub(name, old, new, count=1):
    path = s / name
    text = path.read_text()
    assert text.count(old) == count, (name, old, text.count(old))
    path.write_text(text.replace(old, new))


def append(name, text):
    with (s / name).open("a") as f:
        f.write("\n" + text + "\n")


def before(name, anchor, op):
    sub(name, anchor, pilot + 'action("' + op + '",false);\n' + anchor)


def mark(name, method, op):
    path = s / name
    text = path.read_text()
    a = "fn " + method + "("
    assert text.count(a) == 1, (method, text.count(a))
    pos = text.index("{", text.index(a)) + 1
    path.write_text(text[:pos] + pilot + 'action("' + op + '",false);' + text[pos:])


a = "relocate/audit.rs"
(s / "relocate/audit").mkdir(exist_ok=True)
shutil.copyfile(here / "pilot.rs", s / "relocate/audit/pilot.rs")
append(a, "pub(in crate::effect::nominal::syntax::script) mod pilot;")
sub(
    a,
    "        if d.weak.ties.len() != b.ties",
    """        Self::inspect(d,b,&t.atoms,v)
    }
    fn inspect(d:&Driver<'_>,b:&Mark,atoms:&[Atom],v:&Data)->Test<Self>{
        if d.weak.ties.len() != b.ties""",
)
sub(a, "for x in &t.atoms", "for x in atoms")
sub(
    a,
    "        let mut atoms = Vec::with_capacity(t.atoms.len());",
    """        self.compare_atoms(&t.atoms)
    }
    fn compare_atoms(&self,real:&[Atom])->CheckTape{
        let mut atoms=Vec::with_capacity(real.len());""",
)
sub(a, "if atoms != t.atoms", "if atoms != real")
sub(a, "visible: env.visible.clone(),", "visible: env.visible.unwatched(),")
for anchor, op in [
    ("transit: bool) {", "action(name,transit)"),
    ("pc: usize) {", "event(kind,id,pc)"),
    ("block(reason: &'static str) {", "action(reason,false)"),
]:
    sub(a, anchor, anchor + "\n        pilot::" + op + ";")
sub(
    "apply.rs",
    """        let result=if self.calls.is_some() {
            self.check_call(f, local, bound_at, site)
        }else{
            self.expand_call(f,local,bound_at,site)
        };""",
    """        let result=relocate::audit::pilot::around(self,f,local,bound_at,site,|d,local,bound_at|{
            if d.calls.is_some(){d.check_call(f,local,bound_at,site)}
            else {d.expand_call(f,local,bound_at,site)}
        });""",
)
append(
    "apply/dag.rs",
    """impl Driver<'_>{
    pub(in super::super) fn stop_recording(&mut self){
        self.calls.as_mut().unwrap().recording=None;
    }
}""",
)
for fn, op in (("reset", "clear"), ("flush", "summary")):
    anchor = "pub(super) fn " + fn + "() {"
    sub("probe.rs", anchor, anchor + "\n    relocate::audit::pilot::" + op + "();")
for anchor, op in [
    ("pub(super) fn cast(i: usize, pc: usize) {", "cast"),
    ("pub(super) fn first_use() {", "weak-first"),
]:
    sub("relocate.rs", anchor, anchor + 'audit::pilot::action("' + op + '",false);')
cb = "effects/callback.rs"
sub(cb, "struct Visibility {", "struct Visibility {\n    watchers:Vec<Rc<()>>,")
append(
    cb,
    """impl Visibility{
    fn merge_watches(&mut self,other:impl IntoIterator<Item=Rc<()>>){
        for item in other {
            if !self.watchers.iter().any(|w|Rc::ptr_eq(w,&item)){self.watchers.push(item)}
        }
    }
    pub(in super::super) fn watching(&mut self,x:Rc<()>){self.watchers.push(x);}
    pub(in super::super) fn unwatched(&self)->Self {
        let mut out=self.clone();
        out.watchers.clear();
        out
    }
}""",
)
sub(
    cb,
    "        self.scopes.clone_from(&env.visible.scopes);",
    """        self.merge_watches(env.visible.watchers.iter().cloned());
        self.scopes.clone_from(&env.visible.scopes);""",
)
sub(
    cb,
    "        let captured = self.scopes.clone();",
    """        let markers=std::mem::take(&mut self.watchers);
        let captured = self.scopes.clone();""",
)
sub(
    cb,
    "        self.clone_from(caller);",
    "        self.clone_from(caller); self.merge_watches(markers);",
)
sub(
    cb,
    "        move |mut result, effects| {",
    "        move |mut result:Data, effects| {\n       if "
    + pilot
    + "active() && !result.inert_product(){"
    + pilot
    + 'action("may-release",false);}',
)
before(
    cb,
    "                    visibility::leave(at > before, || scopes[start..].contains(&at))",
    "release",
)
before(cb, "        let barriers = std::iter::successors(Some(&f.window)", "barrier")
for token, op in [
    ("self.window.origin.frames.is_empty()", "neutral"),
    ("a.origin.frames[..] == b.origin.frames[..]", "join-field"),
]:
    sub(cb, "&& " + token, "&& {" + pilot + 'action("' + op + '",false);' + token + "}")
for method in ["installed_at", "at_call", "cross", "capture"]:
    mark(cb, method, method)
mark("effects.rs", "perform", "perform")
mark("effects/shared.rs", "call_shared", "shared-effect")
mark("effects/tail.rs", "recursive_body", "recursive")
before(
    "junction.rs",
    "        let index = self\n            .conditions\n            .iter()\n            .rposition(|b| env.visible.conditions()",
    "condition-query",
)
for path, field in [
    ("reply.rs", "env.visible.clone()"),
    ("thunk.rs", "env.visible.clone()"),
    ("tail/returned.rs", "local.visible.clone()"),
    ("tail/returned/stages.rs", "frame.initial.visible,"),
]:
    sub(
        "effects/" + path,
        field,
        "{"
        + pilot
        + 'action("capture-visible",false);'
        + field.rstrip(",")
        + "}"
        + ("," if field.endswith(",") else ""),
    )
before(
    "effects/thunk.rs",
    "            return self.invoke_targets(\n                from,\n                env,",
    "invocation",
)

# If a previously compiled child installed a scalar specialization, the
# following invocation can have a different cell count and no labels.
where = "        let body = self.closed(d, &result);"
sub(
    "scalar_calls.rs",
    where,
    where + "\n        if body.is_some(){" + pilot + 'action("scalar-save",false);}',
)
