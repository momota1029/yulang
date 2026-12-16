//! Export the value path to the Boolean test and the residual row
//! from the same invocation as the selected arm or optional result.
use super::*;
use crate::effect::infer::Row;
use std::fmt::Write;

impl Graph {
    pub(in super::super) fn guard_report(&self, root: Id, ty: &Ty) -> Option<Box<str>> {
        let [guard] = self.guards.as_slice() else {
            return None;
        };
        let Ty::Arrow(domain, row, out) = ty else {
            return None;
        };
        let item: &Ty = match &**out {
            Ty::Enum(head, item) if head.name.as_ref() == "opt" && self.operations.is_empty() => {
                item
            }
            Ty::Output(..) => out,
            _ => return None,
        };
        let Ty::Output(vars, bound) = item else {
            return None;
        };
        let Ty::Input(input, Some(upper)) = **domain else {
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
        let a = self.ports[root].arrow?;
        let bit = Bound::scalar(Base::Bool);
        if !vars.is_empty()
            || *bound != Bound::scalar(Base::Int)
            || a.input != input
            || upper != bit
            || self.ports[*guard].upper != Some(bit)
            || id != action
            || self.computations.get(&input) != Some(action)
            || self.members.as_slice() != [root]
            || !self.visible(a.latent).is_empty()
            || !self.elements.is_empty()
            || !self.value_roots.is_empty()
            || !self.row_roots.is_empty()
            || self.template.is_some()
        {
            return None;
        }
        let mut values = Vec::new();
        let mut plain = true;
        visit(
            *guard,
            |i| &self.ports[i].before,
            |to| {
                let p = &self.ports[to];
                plain &= self.leaf(to)
                    && !self.product_bounds.contains_key(&to)
                    && (p.lower == Bound::default() || (to == input && p.lower == bit));
                values.extend(p.before.iter().map(|&from| (from, to)));
            },
        );
        let rows = self.report_edges();
        let result = a.latent;
        plain.then(|| {
            format!(
                "⟨{action},{result},{rows:?},{input},{guard},{values:?},{allowed:?},{excluded:?}⟩"
            )
            .into_boxed_str()
        })
    }
}

pub(super) fn check(prelude: &Prelude, proof: &mut String) {
    proof.push_str("\nnamespace GuardChecks\nopen Fresh.Effect.ScriptRows.Guard\n");
    for (i, (permission, body, arm)) in [
        ("junction", "if x: 7", false),
        ("junction", "7 if x", false),
        ("noise", "if x: 7", false),
        ("junction", "case true: _ if x -> 7, _ -> 9", true),
        ("junction", "catch true:\n    _ if x -> 7\n    _ -> 9", true),
        (
            "junction",
            "catch noise::go():\n    noise::go(),k if x -> 7\n    noise::go(),k -> 9",
            true,
        ),
        ("noise", "case true: _ if x -> 7, _ -> 9", true),
        ("noise", "catch true:\n    _ if x -> 7\n    _ -> 9", true),
    ]
    .into_iter()
    .enumerate()
    {
        let result = if arm { "int" } else { "bool" };
        let mut src = format!(
            "act noise:\n    our go: () -> {result}
our test (x:[{permission}] bool) = {body}
our disj () = junction::or()
our conj () = junction::and()
our finish () = junction::ret true"
        );
        let cases: &[&[bool]] = &[&[], &[false], &[true], &[false, true], &[true, false, true]];
        let open = permission == "junction";
        if open {
            for all in ["any", "all"] {
                for values in cases {
                    write!(src, "\ntest ({all} {values:?})").unwrap();
                }
            }
        }
        let script = prelude.compile_script(src.into()).unwrap();
        let schemes = script.schemes();
        let op = |i: usize| {
            let step = schemes[i]
                .1
                .activate(&[], &[Row::new()])
                .unwrap()
                .steps
                .remove(0);
            assert_eq!(step.len(), 1);
            let m = step.into_iter().next().unwrap();
            (m.parent, m.op)
        };
        let (a, b, c) = (op(1), op(2), op(3));
        let graph = schemes[0].1.guard_report.as_ref().expect(body);
        writeln!(
            proof,
            "def g{i} : CollectorCheck.Report := {graph}
def j{i} : Guard.Ops := ⟨key {a:?},key {b:?},key {c:?}⟩
theorem valid{i} : Guard.check g{i} j{i} = true := by decide +kernel
example : Guard.permitted g{i} j{i} = {open} := by decide +kernel
example : Guard.check ({{g{i} with excluded := [{b:?}]}}) j{i} = false := by decide +kernel
theorem residual{i} {{n : Nat}} (xs : List (Fresh.Effect.Mark n)) (y) :
    y ∈ Yulang.Directed.residual Yulang.JunctionEffects.handled (Guard.test g{i} j{i} xs) ↔
      ∃ x, g{i}.forced (fun z => z ∈ xs) x ∧ Guard.encode g{i} j{i} x = y :=
  Guard.passes g{i} j{i} valid{i} xs y
#print axioms valid{i}
#print axioms residual{i}"
        )
        .unwrap();
        if !open {
            continue;
        }
        let roots = script.run(&mut Vec::new(), 128).unwrap();
        assert_eq!(roots.len(), cases.len() * 2);
        for (j, actual) in roots.iter().enumerate() {
            let all = j >= cases.len();
            let bs = cases[j % cases.len()];
            if arm {
                let value = actual.parse::<u64>().unwrap();
                writeln!(proof, "theorem selection{i}_{j} (ext : Yulang.SignatureRequests.Signature Fresh.Effect.Key) :
    Fresh.Condition.ArmGate.select true (Guard.test g{i} j{i} (Guard.inputs (n := 0) j{i}))
      (Guard.choices ext {all} {bs:?}) (.pure (7 : Nat)) (.pure 9) = .pure {value} := by
  rw [Guard.arm g{i} j{i} valid{i} (by decide +kernel)]
  rfl
#print axioms selection{i}_{j}").unwrap();
                continue;
            }
            let value = match actual.as_str() {
                "opt::nil" => "none",
                "opt::just 7" => "(some 7)",
                _ => panic!("{actual}"),
            };
            writeln!(proof, "theorem observation{i}_{j} (ext : Yulang.SignatureRequests.Signature Fresh.Effect.Key) :
    Fresh.Condition.Optional.step (Guard.test g{i} j{i} (Guard.inputs (n := 0) j{i}))
      (Guard.choices ext {all} {bs:?}) (.pure (7 : Nat)) (.pure none) = .pure {value} :=
  (Guard.execute (n := 0) (ext := ext) g{i} j{i} valid{i} (by decide +kernel) {all} {bs:?} (7 : Nat)).2
#print axioms observation{i}_{j}").unwrap();
        }
    }
    proof.push_str("end GuardChecks\n");
}
