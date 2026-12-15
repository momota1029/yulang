//! Export the value slice of the role and result. Arguments supplied
//! to k are checked separately by the source reader in source/state.
use super::*;
use std::fmt::Write;

impl Graph {
    pub(in super::super) fn arithmetic_report(
        &self,
        root: Id,
        mut ty: &Ty,
        roles: &[Requirement],
    ) -> Option<Box<str>> {
        if roles.is_empty()
            || roles.len() != self.operators.len()
            || self.members != [root]
            || self.template.is_some()
            || !self.elements.is_empty()
            || !self.value_roots.is_empty()
            || !self.product_bounds.is_empty()
        {
            return None;
        }
        let mut seeds = Vec::new();
        let mut port = root;
        while let Ty::Arrow(input, _, tail) = ty {
            let a = self.ports[port].arrow?;
            if !matches!(input.as_ref(), Ty::Input(i,None) if *i == a.input) {
                return None;
            }
            seeds.push(a.input);
            port = a.output;
            ty = tail;
        }
        let Ty::Output(vars, lower) = ty else {
            return None;
        };
        if *lower != Bound::default() {
            return None;
        }
        let mut views = Vec::new();
        for (&(carrier, out, op), d) in self.operators.iter().zip(roles) {
            if op != d.op || d.output != (op == Arithmetic::Div).then_some((out, None)) {
                return None;
            }
            if op == Arithmetic::Div {
                seeds.push(out);
            }
            views.push((carrier, &d.inputs));
        }
        // The certificate checks the expanded view in terms of
        // seeds. Each retained internal edge must already have every
        // one of its inputs in the result.
        let mut expanded = vars.clone();
        for role in roles {
            if role.derived() && expanded.contains(&role.carrier) {
                if !role.inputs.iter().all(|i| vars.contains(i)) {
                    return None;
                }
                expanded.retain(|&i| i != role.carrier);
            }
        }
        views.push((port, &expanded));
        let mut slice = std::collections::BTreeSet::new();
        for &(i, _) in &views {
            visit(
                i,
                |j| &self.ports[j].before,
                |j| {
                    slice.insert(j);
                },
            );
        }
        let mut edges = Vec::new();
        for i in slice {
            let p = &self.ports[i];
            if !self.leaf(i) || p.upper.is_some() || p.lower != Bound::default() {
                return None;
            }
            edges.extend(p.before.iter().map(|&j| (j, i)));
        }
        let values = format!("⟨{edges:?},{seeds:?},{views:?}⟩");
        if self.computations.is_empty() {
            return Some(values.into_boxed_str());
        }
        let [arg] = seeds.as_slice() else { return None };
        let [(carrier, _, Arithmetic::Add)] = self.operators.as_slice() else {
            return None;
        };
        Some(
            format!("values := {values}, arg := {arg}, carrier := {carrier}, result := {port}")
                .into_boxed_str(),
        )
    }
}

pub(super) fn check(prelude: &Prelude, proof: &mut String) {
    proof.push_str("namespace ArithmeticChecks\n");
    for (i, body) in [
        "x = x+x",
        "x y = x.add y",
        "x y = x/y",
        "x y z = x+y+z",
        "x y = x/y + x/y",
    ]
    .into_iter()
    .enumerate()
    {
        let src = format!("our f {body}");
        let script = prelude.compile_script(src.into()).unwrap();
        let schemes = script.schemes();
        let graph = schemes[0].1.arithmetic_report.as_deref().expect(body);
        writeln!(
            proof,
            "def g{i} : Arithmetic.Report := {graph}
theorem valid{i} : g{i}.check = true := by decide +kernel
example : ({{g{i} with seeds := []}}).check = false := by decide +kernel
theorem precise{i} {{V : Type}} (ρ accepts : Nat → V → Prop) :
    (∃ m, g{i}.Model ρ m ∧ ∀ p ∈ g{i}.views, ∀ v, m p.1 v → accepts p.1 v) ↔
      ∀ p ∈ g{i}.views, ∀ v, Arithmetic.Report.opened ρ p.2 v → accepts p.1 v :=
  g{i}.principal ρ valid{i} accepts
#print axioms precise{i}"
        )
        .unwrap();
    }
    let src = "act ask:
    our get: () -> int
our h(x: [ask] _) = catch x:
    ask::get(), k -> k 10 + k 20
    v -> v
h (ask::get() + 3)";
    let script = prelude.compile_script(src.into()).unwrap();
    let schemes = script.schemes();
    let graph = schemes[0].1.state_report.as_deref().expect(src);
    let roots = script.run(&mut Vec::new(), 128).unwrap();
    let [answer] = roots.as_slice() else {
        panic!("{src}")
    };
    let answer = answer.parse::<u64>().unwrap();
    writeln!(proof,"def h : Arithmetic.Two := {graph}
theorem checked : h.check = true := by decide +kernel
example : ({{h with rows := {{h.rows with excluded := [h.target]}}}}).check = false := by decide +kernel
example : ({{h with values := {{h.values with views := [(h.carrier,[]),(h.result,[h.arg])]}}}}).check = false := by decide +kernel
open Fresh.Effect
theorem run {{n : Nat}} {{V : Type}} (ρ : Nat → V → Prop) (op : V → V → V)
    (preserves : ∀ x y, ρ h.arg x → ρ h.arg y → ρ h.arg (op x y))
    (q : Row n) (t : Trace n V) (ht : t.Fits q (ρ h.arg)) :
    (h.interpret op t).Fits (h.rows.forced h.rows.result q) (h.values.least ρ h.result) :=
  h.execution checked ρ op preserves q t ht
def action : Trace 0 Nat := .ask (raw (key h.target)) 0 fun x => .ret (x+3)
theorem answer : h.interpret Nat.add action = .ret {answer} := by rfl
#print axioms run
#print axioms answer
end ArithmeticChecks").unwrap();
}
