//! Check actual compiler constraints with Fresh.ScriptCollectorCheck.
//! Test builds export only numeric data. No source text is evaluated by Lean.
use super::*;
use crate::effect::nominal::syntax::Prelude;

impl Graph {
    pub(super) fn collector_report(&self, root: Id, ty: &Ty) -> Option<Box<str>> {
        let Ty::Arrow(input, row, output) = ty else {
            return None;
        };
        let Ty::Input(value, None) = &**input else {
            return None;
        };
        let Ty::List(item, element, None) = &**output else {
            return None;
        };
        let Ty::Output(vars, lower) = &**element else {
            return None;
        };
        let (action, grant) = row.argument.as_deref()?;
        let Permission::Only(allowed) = &grant.permission else {
            return None;
        };
        let [Atom::Return(id, Transport::Call, excluded, None)] = row.result.as_slice() else {
            return None;
        };
        let a = self.ports[root].arrow?;
        // Only one external input, no seeded effects, no dynamic
        // consumer, and a direct projection of the input element type.
        if id != action
            || a.input != *value
            || vars != &[*value]
            || *lower != Bound::default()
            || self.computations.get(value) != Some(action)
            || self.lists.get(&a.output) != Some(item)
            || !self.operations.is_empty()
            || self.members.as_slice() != [root]
            || !self.value_roots.is_empty()
            || !self.row_roots.is_empty()
            || self.template.is_some()
        {
            return None;
        }
        let mut rows = Vec::new();
        for (to, sources) in self.rows.iter().enumerate() {
            let keys = self.handled.get(&to).map(Vec::as_slice).unwrap_or_default();
            rows.extend(sources.iter().map(|&from| (from, to, keys)));
        }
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
                    && !self.product_bounds.contains_key(&to);
                values.extend(p.before.iter().map(|&from| (from, to)));
            },
        );
        let result = a.latent;
        plain.then(|| {
            format!(
                "⟨{action},{result},{rows:?},{value},{item},{values:?},{allowed:?},{excluded:?}⟩"
            )
            .into_boxed_str()
        })
    }
}

#[test]
fn check_collector_graphs() {
    use crate::effect::infer::Row;
    use std::fmt::Write;
    let prelude = Prelude::standard().unwrap();
    let mut proof = String::from(
        "import Fresh.ScriptCollectorCheck\nopen Fresh.Effect.ScriptRows\nopen CollectorCheck\n",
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
    }
    if let Some(path) = std::env::var_os("YULANG_COLLECTOR_REPORT") {
        std::fs::write(path, proof).unwrap();
    }
}
