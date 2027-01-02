"""Patch only a private archive of the pinned revision."""

import hashlib
import shutil
import sys
from pathlib import Path

root = Path(sys.argv[1]).resolve(strict=True)
assert not any((p / ".git").exists() for p in (root, *root.parents))
source = root / "lib/std/control/flow.yu"
assert (
    hashlib.sha256(source.read_bytes()).hexdigest()
    == "88d207c2eaf3c64849c3bec87e1a7b6dc990bcd1da059948fbe2cce5293a2b38"
)
s = root / "crates/yu-core/src/effect/nominal/syntax/script"


def replace(file, old, new):
    text = file.read_text()
    assert text.count(old) == 1, (file, old)
    file.write_text(text.replace(old, new))


def before(file, old, code):
    replace(file, old, code + "\n" + old)


shutil.copyfile(Path(__file__).with_name("flow.rs"), s / "trial.rs")
module = s.with_suffix(".rs")
before(module, "mod scalar_calls;", "mod trial;")
before(
    module,
    "let link = self.link_script(&surface, file, false, None, None)?;\n        let mut report = Vec::new();",
    "trial::reset();",
)
before(
    module, "Ok((warnings, report))\n    }\n\n    fn check_linked(", "trial::flush();"
)
replace(
    s / "apply/dag.rs",
    "    check_only: bool,",
    "    check_only: bool,\n    pub(in super::super) trial: bool,",
)
before(
    module,
    "        d.cell_planning = Some(match report.as_ref() {",
    "        if let Some(c) = &mut d.calls {c.trial=check_only;}",
)
before(
    s / "flow.rs",
    "    pub(super) runner: Data,",
    "    pub(super) stock: Option<[Node;2]>,",
)
before(
    s / "flow.rs",
    "            runner,\n            operations:",
    "            stock: trial::stock(&module),",
)
before(
    s / "apply.rs",
    "        if self.calls.is_some() {\n            return self.check_call(f, local, bound_at, site);",
    """
        let _timer=trial::enter(||{
            let stock=self.loops.as_ref().and_then(|f| f.stock.as_ref());
            Some(if stock.is_some_and(|a|a[0].ancestors().last()==f.body.ancestors().last()) {0} else {1})
        });""",
)
before(
    s / "apply.rs",
    "        let mut local = Rc::unwrap_or_clone(closure);\n        if local.role_slots.is_some() {",
    "        let _timer=trial::enter(||(lambda.kind()==K::ForStatement).then_some(2));",
)
replace(
    s / "effects.rs",
    """        self.install_with_parents(env, env.clone(), spec, parents, expr, |d, e| {
            d.expr(e, &body)
        })""",
    """
        let Some(which) = self.loops.as_ref().and_then(|f| f.stock.as_ref())
            .and_then(|pair| pair.iter().position(|n| n==expr
                && n.ancestors().last()==expr.ancestors().last()
                && n.ancestors().last()==body.ancestors().last()))
            .filter(|_| self.calls.as_ref().is_some_and(|c| c.trial) && self.cps.is_none())
        else {
            return self.install_with_parents(env, env.clone(), spec, parents, expr, |d,e| d.expr(e,&body));
        };
        // Retain the original delimiter while elaborating the action. No
        // speculative second visit: decide only after it has returned.
        let local=env.clone();
        let mut inside=env.clone();
        let region=self.begin_action(&mut inside, parents);
        let value=self.expr(&mut inside,&body)?;
        drop(inside);
        let _timer=trial::enter(|| Some(3+which));
        let owner=region.owner;
        let e=&mut self.effects;
        let reason=if e.sends.len()!=region.start {1}
            else if !matches!(&value,Data::Tuple(t) if t.is_empty()) {2}
            else if !e.tails.is_empty() {3}
            else if !e.calling.is_empty() || e.replies.contains_key(&owner)
                || e.forwards.contains_key(&owner) || e.recursive.contains_key(&owner)
                || e.emitting_arms.iter().any(|(h, n)| Rc::ptr_eq(h,&spec) && n==expr)
                || e.routes.contains_key(&owner) || e.active.last()!=Some(&owner) {4}
            else {0};
        if reason!=0 {
            trial::record(which,reason);
            return self.finish_action(region,local,spec,expr,value);
        }
        if trial::mode()==3 {
            // Deliberately lossy negative control for the two cut cases.
            e.active.pop();
            e.parents.remove(&owner);
            return Ok(value);
        }
        if e.in_box {
            trial::record(which,4);
            return self.finish_action(region,local,spec,expr,value);
        }
        self.stock_finish(region,local,spec,expr,value,which)""",
)
with (s / "effects/emit.rs").open("a") as out:
    out.write("\n" + Path(__file__).with_name("emit.rs").read_text())
    out.write("""
impl Driver<'_> {
    pub(super) fn stock_finish(&mut self, region:Action, local:Env, spec:Rc<Template>, site:&Node, value:Data, which:usize)->Check<Data> {
        let Some(plan)=self.loop_plan(&local,&spec,&region,which) else {
            trial::record(which,4);
            return self.finish_action(region,local,spec,site,value);
        };
        let mode=trial::mode();
        trial::record(which, if mode==0 {0}else{5});
        if mode==1 {
            self.install_plan(&plan);
            return Ok(value);
        }
        let start=region.start;
        let result=self.finish_action(region,local,spec,site,value)?;
        if mode==2 {
            self.audit_plan(&plan,&result,start);
        }
        Ok(result)
    }
}
""")
