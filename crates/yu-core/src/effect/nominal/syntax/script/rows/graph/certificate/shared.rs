//! Recheck a closed projection over all uses of a computed binding.
//! Keep the actual graph, including unrelated roots and repeated ports.
use super::*;
use crate::effect::infer::Row;
use std::fmt::Write;

impl Graph {
    pub(in super::super) fn shared_report(&self, root: Id, ty: &Ty) -> Option<Box<str>> {
        if self.shared_rows.is_empty()
            || !self.projections.contains(&root)
            || !self.row_roots.is_empty()
            || !self.calls.is_empty()
            || !self.boundaries.is_empty()
        {
            return None;
        }
        let Ty::Arrow(input, row, out) = ty else {
            return None;
        };
        if !matches!(input.as_ref(), Ty::Input(..))
            || !matches!(out.as_ref(), Ty::Output(..))
            || !row.arguments.is_empty()
        {
            return None;
        }
        let result = self.ports[root].arrow?.latent;
        let starts: Vec<_> = self
            .operations
            .iter()
            .map(|(i, op)| (*i, (op.parent, op.op)))
            .collect();
        let mut emitted = Vec::new();
        for atom in &row.result {
            let Atom::Op(op, None) = atom else {
                return None;
            };
            emitted.push((op.parent, op.op));
        }
        let layout = &self.shared_rows;
        let edges = self.report_edges();
        Some(format!("⟨{result},{edges:?},{starts:?},{layout:?},{emitted:?}⟩").into_boxed_str())
    }
}

pub(super) fn check(prelude: &Prelude, proof: &mut String) {
    proof.push_str("namespace SharedChecks\n");
    for (i, alias) in ["p", "id id"].iter().enumerate() {
        let src = format!(
            "act a:
    our get: () -> int
act b:
    our get: () -> int
my ra ()=a::get()
my rb ()=b::get()
my id x=x
my p=id id
my q={alias}
our f ()=p ra ()
our g ()=q rb ()
catch f (): a::get(), k -> k 3
catch g (): b::get(), k -> k 4"
        );
        let script = prelude.compile_script(src.as_str().into()).unwrap();
        assert_eq!(script.run(&mut Vec::new(), 128).unwrap(), ["3", "4"]);
        let schemes = script.schemes();
        assert_eq!(schemes.len(), 2);
        for (name, s) in schemes {
            let graph = s
                .shared_report
                .as_ref()
                .unwrap_or_else(|| panic!("{src}\n{s:?}"));
            let actual = s.activate(&[], &[Row::new()]).unwrap().steps.remove(0);
            assert_eq!(actual.len(), 2 - i);
            writeln!(
                proof,
                "def {name}{i} : Shared.Report := {graph}
theorem checked_{name}{i} : {name}{i}.check = true := by decide +kernel
example : ({{{name}{i} with emitted := []}}).check = false := by decide +kernel
example : ({{{name}{i} with starts := []}}).check = false := by decide +kernel
#print axioms checked_{name}{i}"
            )
            .unwrap();
        }
    }
    proof.push_str("example : ({f1 with layout := f1.layout.map (fun (p : Nat × Nat) => (0,p.2))}).check = false := by decide +kernel\nend SharedChecks\n");
}
