//! Check actual compiler constraints with Fresh.ScriptCollectorCheck.
//! Test builds export only numeric data. No source text is evaluated by Lean.
use super::*;
use crate::effect::nominal::syntax::Prelude;

mod arithmetic;
mod branches;
mod callback_routes;
mod callback_state;
mod captured;
mod context;
mod dictionary;
mod exchange;
mod families;
mod fold;
mod for_in;
mod fresh;
mod guard;
mod host;
mod index_role;
mod indexed;
mod local;
mod multiplicity;
mod once;
mod payload;
mod prerequisites;
mod recursive;
mod reentry;
mod reply;
mod selected;
mod shared;
pub(super) mod stages;
mod state;

impl crate::effect::nominal::syntax::script::Script {
    fn collector_steps(&self) -> Vec<crate::recursive::branch::Step> {
        use crate::effect::nominal::syntax::script::Event;
        self.code
            .replay_assignments(&self.steps, |i| {
                matches!(self.publish.get(i), Some(Event::Private))
            })
            .expect("prepared assignments must match the executable image")
    }
}

impl Graph {
    fn report_edges(&self) -> Vec<(Id, Id, &[Key])> {
        let mut rows = Vec::new();
        for (to, sources) in self.rows.iter().enumerate() {
            let keys = self.handled.get(&to).map(Vec::as_slice).unwrap_or_default();
            rows.extend(sources.iter().map(|&from| (from, to, keys)));
        }
        rows
    }

    pub(super) fn collector_report(
        &self,
        root: Id,
        ty: &Ty,
        elements: &[Element],
    ) -> Option<Box<str>> {
        let Ty::Arrow(input, row, output) = ty else {
            return None;
        };
        let Ty::Input(value, None) = &**input else {
            return None;
        };
        let a = self.ports[root].arrow?;
        let (item, element): (_, &Ty) = match &**output {
            Ty::List(item, element, None, _) if self.lists.get(&a.output) == Some(item) => {
                (item, element)
            }
            Ty::Enum(head, element) => {
                let (actual, id) = self.variants.get(&a.output)?;
                if actual.owner != head.owner {
                    return None;
                }
                (id, element)
            }
            Ty::Output(..) => {
                // A single read of a collected list. Do not accept a
                // scalar result that bypasses its element center.
                let &[(xs, key, read)] = self.reads.as_slice() else {
                    return None;
                };
                let item = *self.lists.get(&xs)?;
                let int = Bound::scalar(Base::Int);
                if !elements.is_empty()
                    || self.ports[key].lower != int
                    || self.ports[key].upper != Some(int)
                    || (item != read && self.ports[read].before.as_slice() != [item])
                    || (read != a.output && self.ports[a.output].before.as_slice() != [read])
                {
                    return None;
                }
                (&a.output, output)
            }
            _ => return None,
        };
        let Ty::Output(vars, lower) = element else {
            return None;
        };
        let [(action, grant)] = &*row.arguments else {
            return None;
        };
        let Permission::Only(allowed) = &grant.permission else {
            return None;
        };
        let [Atom::Return(id, Transport::Call, excluded, None)] = row.result.as_slice() else {
            return None;
        };
        // Check either the computation's value or its sole Fold item.
        // In the latter case all locally seeded requests are exported.
        let source = match (elements, self.elements.as_slice()) {
            ([], []) if self.operations.is_empty() => *value,
            ([fold], [(_, None, actual)])
                if fold.inputs == [*value] && fold.item == *actual && fold.upper.is_none() =>
            {
                fold.item
            }
            _ => return None,
        };
        if id != action
            || a.input != *value
            || vars != &[source]
            || *lower != Bound::default()
            || self.computations.get(value) != Some(action)
            || self.members.as_slice() != [root]
            || !self.value_roots.is_empty()
            || !self.row_roots.is_empty()
            || self.template.is_some()
        {
            return None;
        }
        let rows = self.report_edges();
        // Project the backward slice from the result element, preserving
        // all cycles. Reject constrained leaves outside this fragment.
        let mut values = Vec::new();
        let mut plain = true;
        visit(
            *item,
            |i| &self.ports[i].before,
            |to| {
                let p = &self.ports[to];
                plain &= p.upper.is_none()
                    && p.lower == Bound::default()
                    && p.arrow.is_none()
                    && !self.products.contains_key(&to)
                    && !self.lists.contains_key(&to)
                    && !self.variants.contains_key(&to)
                    && !self.product_bounds.contains_key(&to);
                values.extend(p.before.iter().map(|&from| (from, to)));
            },
        );
        let result = a.latent;
        plain.then(|| {
            let report = format!(
                "⟨{action},{result},{rows:?},{source},{item},{values:?},{allowed:?},{excluded:?}⟩"
            );
            if elements.is_empty() {
                return report.into_boxed_str();
            }
            let starts: Vec<_> = self
                .operations
                .iter()
                .map(|(i, op)| (*i, (op.parent, op.op)))
                .collect();
            format!("⟨{report},{starts:?}⟩").into_boxed_str()
        })
    }
}

#[test]
fn check_collector_graphs() {
    use crate::effect::infer::Row;
    use std::fmt::Write;
    let prelude = Prelude::standard().unwrap();
    let mut proof = String::from(
        "import Fresh.ScriptRowProbe\nimport Fresh.ScriptReceiverPort\nimport Fresh.ScriptStageExecution\nimport Fresh.ScriptGuardSyntax\nimport Fresh.ScriptReplaySource\nimport Fresh.ScriptReplyFold\nimport Fresh.ScriptFamilyHandler\nimport Fresh.ScriptLocal\nimport Fresh.ScriptIndexResume\nimport Fresh.ScriptAttachedRole\nimport Fresh.ScriptMethodBody\nimport Fresh.ScriptDictionaryDispatch\nimport Fresh.ScriptRecursiveMember\nimport Fresh.ScriptMethodPermission\nimport Fresh.ScriptDictionaryRows\nimport Fresh.ScriptCollectorIndex\nimport Fresh.ScriptArmCondition\nimport Fresh.ScriptFoldCheck\nimport Fresh.ScriptForIn\nimport Fresh.ScriptStored\nimport Fresh.ScriptSelectedLeast\nimport Fresh.ScriptDisplay\nimport Fresh.ScriptArithmetic\nimport Fresh.ScriptCapturedCall\nimport Fresh.ScriptContextRuns\nimport Fresh.ScriptReply\nimport Fresh.ScriptCallbackTransfer\nimport Fresh.ScriptFreshCallback\nimport Fresh.ScriptPayloadCallback\nimport Fresh.ScriptSequenceLeast\nopen Fresh.Effect.ScriptRows\nopen CollectorCheck\n",
    );
    for (i, (defs, name, pick, reject)) in [
        (
            "act nd:
    our branch: () -> bool
    our reject: () -> never
our collect (x:[nd] _) = catch x:
    nd::branch(), k -> collect (k true) + collect (k false)
    nd::reject(), _ -> []
    v -> [v]",
            "collect",
            "nd::branch()",
            "nd::reject()",
        ),
        (
            "our gather (x:[nondet] _) = nondet::list x",
            "gather",
            "nondet::branch()",
            "nondet::reject()",
        ),
        (
            "our dot (x:[nondet] _) = x.list",
            "dot",
            "nondet::branch()",
            "nondet::reject()",
        ),
    ]
    .into_iter()
    .enumerate()
    {
        // Build both representations together. Include nesting in
        // either arm, a failed branch, and repeated equal answers.
        let lit = |v: u64| (v.to_string(), format!("(.value {v})"));
        let fail = || (reject.to_owned(), ".reject".to_owned());
        let branch = |(a, x): (String, String), (b, y): (String, String)| {
            (
                format!("(if {pick}: {a} else: {b})"),
                format!("(.branch {x} {y})"),
            )
        };
        let cases = [
            branch(branch(lit(1), lit(2)), lit(3)),
            branch(fail(), lit(4)),
            branch(lit(5), branch(lit(6), lit(5))),
            branch(fail(), fail()),
        ];
        let mut src = format!("{defs}\nour choose () = {pick}\nour fail () = {reject}");
        for (arg, _) in &cases {
            write!(src, "\n{name} {arg}").unwrap();
        }
        let script = prelude.compile_script(src.into()).unwrap();
        let roots = script.run(&mut Vec::new(), 128).unwrap();
        assert_eq!(roots, ["[1, 2, 3]", "[4]", "[5, 6, 5]", "[]"]);
        let schemes = script.schemes();
        let op = |i: usize| {
            let set = schemes[i]
                .1
                .activate(&[], &[Row::new()])
                .unwrap()
                .steps
                .remove(0);
            assert_eq!(set.len(), 1);
            let mark = set.into_iter().next().unwrap();
            (mark.parent, mark.op)
        };
        let graph = schemes[0].1.collector_report.as_ref().expect(name);
        let (p, q) = (op(1), op(2));
        writeln!(
            proof,
            "def report{i} : CollectorCheck.Report := {graph}
def ops{i} : Collect.Ops := ⟨key {p:?},key {q:?},by decide⟩
theorem checked{i} : report{i}.checksCollector ops{i} = true := by decide +kernel
example : ({{report{i} with excluded := [{p:?}]}}).check = false := by decide +kernel
example : ({{report{i} with values := []}}).check = false := by decide +kernel
example : ({{report{i} with rows := (report{i}.action,report{i}.result,[]) :: report{i}.rows}}).check = false := by decide +kernel
theorem correspondence{i} {{n : Nat}} {{α : Type}}
    (input target : Fresh.Effect.Row n) (P Q : α → Prop) (h : ∃ x, P x) :
    ((∀ x, report{i}.forced input x → target x) ∧ report{i}.elements P Q) ↔
      ∀ t : Fresh.Effect.Trace n α, t.Fits input P →
        (Collect.run ops{i} report{i}.mask t).Fits target (Collect.items Q) :=
  report{i}.execution ops{i} checked{i} input target P Q h
#print axioms correspondence{i}
#print axioms checked{i}"
        )
        .unwrap();
        for (j, ((_, tree), value)) in cases.iter().zip(roots).enumerate() {
            let actual: Vec<u64> = serde_json::from_str(&value).unwrap();
            writeln!(
                proof,
                "def tree{i}_{j} : CollectorCheck.Tree := {tree}
theorem result{i}_{j} : Collect.run ops{i} report{i}.mask
    (tree{i}_{j}.action (n := 0) ops{i}) = .ret {actual:?} := by
  rw [CollectorCheck.Tree.run report{i} ops{i} checked{i}]
  rfl
#print axioms result{i}_{j}"
            )
            .unwrap();
        }
        let (parent, _) = pick.split_once("::").unwrap();
        let wrapper = format!("{defs}\nour first(x:[{parent}] _)=({name} x)[0]");
        indexed::check(prelude, &mut proof, i, &wrapper, parent, &cases, graph);
    }
    check_iteration(prelude, &mut proof);
    once::check(prelude, &mut proof);
    guard::check(prelude, &mut proof);
    fold::check(prelude, &mut proof);
    index_role::check(prelude, &mut proof);
    dictionary::check(prelude, &mut proof);
    recursive::check(prelude, &mut proof);
    prerequisites::check(prelude, &mut proof);
    stages::check(prelude, &mut proof);
    crate::effect::nominal::syntax::roles::certificate::check(prelude, &mut proof);
    for_in::check(prelude, &mut proof);
    state::check(prelude, &mut proof);
    context::check(prelude, &mut proof);
    reply::check(prelude, &mut proof);
    exchange::check(prelude, &mut proof);
    local::check(prelude, &mut proof);
    families::check(prelude, &mut proof);
    multiplicity::check(prelude, &mut proof);
    callback_state::check(prelude, &mut proof);
    callback_routes::check(prelude, &mut proof);
    fresh::check(prelude, &mut proof);
    payload::check(prelude, &mut proof);
    shared::check(prelude, &mut proof);
    branches::check(prelude, &mut proof);
    selected::check(prelude, &mut proof);
    reentry::check(prelude, &mut proof);
    captured::check(prelude, &mut proof);
    host::check(prelude, &mut proof);
    arithmetic::check(prelude, &mut proof);
    if let Some(path) = std::env::var_os("YULANG_COLLECTOR_REPORT") {
        std::fs::write(path, proof).unwrap();
    }
}

fn check_iteration(prelude: &Prelude, proof: &mut String) {
    use crate::effect::infer::Row;
    use std::fmt::Write;
    let exit = prelude.exit_operation("sub", "return").unwrap();
    let exit = (exit.parent, exit.op);
    let mut src = String::from(
        "our gather (xs:[nondet] _) = (each xs).list
our pick () = nondet::branch()
our fail () = nondet::reject()",
    );
    let cases: &[&[u64]] = &[&[], &[0], &[8, 3, 8], &[2, 0, 5, 4, 3]];
    for xs in cases {
        write!(src, "\ngather {xs:?}").unwrap();
    }
    src.push_str("\ngather (if nondet::branch(): [1,2] else: [2,3])");
    let script = prelude.compile_script(src.into()).unwrap();
    let schemes = script.schemes();
    let op = |i: usize| {
        let set = schemes[i]
            .1
            .activate(&[], &[Row::new()])
            .unwrap()
            .steps
            .remove(0);
        assert_eq!(set.len(), 1);
        let m = set.into_iter().next().unwrap();
        (m.parent, m.op)
    };
    let (pick, reject) = (op(1), op(2));
    let graph = schemes[0].1.collector_report.as_ref().unwrap();
    let mut roots = script.run(&mut Vec::new(), 128).unwrap();
    let choice: Vec<u64> = serde_json::from_str(&roots.pop().unwrap()).unwrap();
    assert_eq!(choice, [1, 2, 2, 3]);
    writeln!(proof,
        "def iter : Each.Iteration := {graph}
def choices : Collect.Ops := ⟨key {pick:?},key {reject:?},by decide⟩
def exitKey := key {exit:?}
theorem valid : iter.check choices = true := by decide +kernel
example : ({{iter with starts := []}}).check choices = false := by decide +kernel
example : ({{iter with starts := (iter.graph.result,{pick:?}) :: iter.starts}}).check choices = false := by decide +kernel
theorem iteration {{n : Nat}} (input : Fresh.Effect.Row n) (P Q : Nat → Prop) :
    ListFlow.Splits choices input (iter.forced input) ∧
    (iter.graph.elements P Q ↔ ∀ xs, Collect.items P xs →
      (Collect.run choices iter.graph.mask (Each.sub exitKey (Each.loop (n := n) exitKey choices xs))).Fits
        (iter.forced input) (Collect.items Q)) :=
  iter.execution choices valid exitKey (by decide) (by decide) input P Q
#print axioms valid
#print axioms iteration
theorem correspondenceIter {{n : Nat}} (input target : Fresh.Effect.Row n) (P Q : Nat → Prop) :
    ((∀ x, iter.forced input x → target x) ∧ iter.graph.elements P Q) ↔
      ∀ t : Fresh.Effect.Trace n (List Nat), t.Fits input (Collect.items P) →
        (Collect.run choices iter.graph.mask
          (t.bind fun xs => Each.sub exitKey (Each.loop exitKey choices xs))).Fits
            target (Collect.items Q) :=
  iter.full choices valid exitKey (by decide) (by decide) input target P Q
#print axioms correspondenceIter
theorem inputChoice : Collect.run choices iter.graph.mask
    ((Fresh.Effect.Trace.ask (n := 0) (Fresh.Effect.raw choices.pick) 0
      (fun i => .ret (if i = 0 then [1,2] else [2,3]))).bind
        fun xs => Each.sub exitKey (Each.loop exitKey choices xs)) =
      .ret {choice:?} := by
  rw [Collect.run,Fresh.ScriptList.all_paths]
  rfl
#print axioms inputChoice"
    ).unwrap();
    assert_eq!(roots.len(), cases.len());
    for (i, (xs, result)) in cases.iter().zip(roots).enumerate() {
        let actual: Vec<u64> = serde_json::from_str(&result).unwrap();
        assert_eq!(actual, *xs);
        writeln!(
            proof,
            "theorem sequence{i} : Collect.run choices iter.graph.mask
    (Each.sub exitKey (Each.loop (n := 0) exitKey choices {xs:?})) = .ret {actual:?} :=
  Each.run exitKey choices iter.graph (by decide +kernel) (by decide) (by decide) {xs:?}
#print axioms sequence{i}"
        )
        .unwrap();
    }
}
