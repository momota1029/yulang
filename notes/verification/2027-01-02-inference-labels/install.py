"""Instrument an archive already patched by expand and relocate."""

import shutil
import sys
from pathlib import Path

base = Path(__file__).resolve().parent
root = Path(sys.argv[1]).resolve(strict=True)
assert not any((p / ".git").exists() for p in (root, *root.parents))
s = root / "crates/yu-core/src/effect/nominal/syntax/script"


def replace(file, before, after, count=1):
    path = s / file
    text = path.read_text()
    assert text.count(before) == count, (file, before, text.count(before))
    path.write_text(text.replace(before, after))


def append(file, code):
    with (s / file).open("a") as f:
        f.write("\n" + code + "\n")


for name in ("image", "audit", "suffix"):
    shutil.copyfile(base / (name + ".rs"), s / "relocate" / (name + ".rs"))

append("relocate.rs", "mod image;\nmod suffix;\npub(super) mod audit;")
replace(
    "probe.rs",
    "f: &Definition, local: &Env, site: &Node",
    "f: &Rc<Definition>, local: &Env, site: &Node, bound:&apply::BoundAt",
)
replace(
    "apply.rs",
    "probe::start(self,f,&local,site);",
    "probe::start(self,f,&local,site,&bound_at);",
)
replace(
    "probe.rs",
    "            r.before = state(d);",
    """            relocate::audit::start(d,f,local,site,bound,r.id);
            r.before = state(d);""",
)
replace("probe.rs", "relocate::reset();", "relocate::reset();relocate::audit::reset();")
replace(
    "relocate.rs",
    "        let named = compare(false);",
    """        let named = compare(false);
        audit::end(d,&new,result,route,named,prior);""",
)
for name in ("event", "expr", "step", "data"):
    replace("relocate/encode.rs", f"    fn {name}(", f"    pub(super) fn {name}(")


def mark(file, anchor, what, count=1):
    call = "crate::effect::nominal::syntax::script::relocate::audit::"
    replace(file, anchor, call + what + ";\n" + anchor, count)


def block(file, anchor, why, count=1):
    mark(file, anchor, f'block("{why}")', count)


mark(
    "flow.rs",
    "        self.labels.push(Region::default());",
    'record("open",id,self.steps.len())',
)
mark(
    "flow.rs",
    "        self.labels[label].repeats = true;",
    'record("loop",label,self.steps.len())',
)
mark("flow.rs", "        match &mut self.steps[at] {", 'record("patch",at,end)')
mark(
    "flow.rs",
    "        if self.labels[id].closed {",
    """record(if matches!(&value,Data::Tuple(xs) if xs.is_empty()){"unit"}else{"join"},id,self.steps.len())""",
)
mark(
    "flow.rs",
    "        self.labels[id].exits.push(self.steps.len());",
    'record("leave",id,self.steps.len())',
)
mark(
    "flow.rs",
    "        for at in std::mem::take(&mut self.labels[id].exits) {",
    'record("close",id,self.steps.len())',
)
block("flow.rs", "            self.labels[label].closed = true;", "shortcut")
block("junction.rs", "            self.labels[id].closed = true;", "junction")
block("junction.rs", "        let id = self.conditions[index].id;", "junction")
block("labels.rs", "        if self.labels[id].closed {", "return")
block("labels.rs", "        if self.labels[targets.stop].closed {", "transfer")
block("expression.rs", "                self.steps.push(Step::Jump(*target));", "retry")
block("apply.rs", "                if self.labels[id].closed {", "reference")
block("effects/reentry/loops.rs", "        if cell.active.is_none() {", "reentry")
block(
    "effects/reentry/loops.rs",
    "        let mut pending = BTreeMap::new();",
    "reentry",
    2,
)
block(
    "effects/list_cell.rs",
    "        lifetime.loop_read = (lifetime.first_region..self.labels.len())",
    "lifetime",
)
block(
    "effects/list_cell.rs",
    "        lifetime.loop_read.is_some_and(|id| !self.labels[id].closed)",
    "lifetime",
)
block(
    "effects/list_cell.rs",
    "        self.vacant_item_table(array)\n            && self.effects.tails.is_empty()",
    "lifetime",
)
append(
    "flow.rs",
    """impl Region {
    pub(super) fn sealed_label(&self) -> bool {
        self.closed && self.result.is_none() && self.exits.is_empty()
    }
}""",
)
append(
    "effects/callback.rs",
    """impl Visibility {
    pub(in super::super) fn same_visibility(&self, other: &Self) -> bool {
        fn same<T>(a: &Option<Rc<T>>, b: &Option<Rc<T>>) -> bool {
            match (a,b) {
                (None,None)=>true,
                (Some(x),Some(y))=>Rc::ptr_eq(x,y),
                _=>false
            }
        }
        self.scopes == other.scopes && same(&self.frames.0,&other.frames.0)
            && same(&self.guards.0,&other.guards.0) && same(&self.suspended,&other.suspended)
    }
}""",
)
append(
    "effects.rs",
    """impl Effects {
    pub(super) fn label_side(&self) -> [usize;12] {
        [self.active.len(),self.closures.len(),self.item_cells.len(),self.item_owners.len(),
         self.boundaries.len(),self.installations.len(),self.origins.len(),self.tails.len(),
         self.deferred.len(),self.replies.len(),self.host_sites.len(),self.calling.len()]
    }
}""",
)
append(
    "effects/callback.rs",
    """impl Visibility {
    pub(in super::super) fn difference(&self, other: &Self) -> usize {
        usize::from(self.scopes != other.scopes) |
        usize::from(self.frames[..] != other.frames[..])<<1 |
        usize::from(self.guards[..] != other.guards[..])<<2 |
        usize::from(self.suspended.as_ref().map(Rc::as_ptr)!=other.suspended.as_ref().map(Rc::as_ptr))<<3
    }
}""",
)
cb = s / "effects/callback.rs"
code = cb.read_text()
transit = ("enter_parameters", "capture_scopes", "enter", "returning_to")
observed = (
    "protection",
    "guarded",
    "intervening",
    "installations",
    "push",
    "cross_action",
    "pop",
    "admits",
    "enter_exit",
    "exits",
    "exit",
    "enter_condition",
    "leave_condition",
    "conditions",
    "expose",
    "restore",
    "suspend",
    "visible",
)
for k in transit + observed:
    anchor = "fn " + k + "("
    assert code.count(anchor) == (2 if k == "visible" else 1), k
    pos = 0
    for _ in range(code.count(anchor)):
        pos = code.index("{", code.index(anchor, pos)) + 1
        op = f'crate::effect::nominal::syntax::script::relocate::audit::visible("{k}", {str(k in transit).lower()});'
        code = code[:pos] + op + code[pos:]
cb.write_text(code)
