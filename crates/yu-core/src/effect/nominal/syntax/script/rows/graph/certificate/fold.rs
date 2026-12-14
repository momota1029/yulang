//! Two callback rows and three independent value sources. Reject any
//! graph whose constraints cannot be represented by plain inclusion.
use super::*;
use std::fmt::Write;

impl Graph {
    pub(in super::super) fn fold_report(&self, root: Id, elements: &[Element]) -> Option<Box<str>> {
        let ([(source, None, item)], [fold]) = (self.elements.as_slice(), elements) else {
            return None;
        };
        let receiver = self.ports[root].arrow?;
        let partial = self.ports[receiver.output].arrow?;
        let final_call = self.ports[partial.output].arrow?;
        let first = self.ports[final_call.input].arrow?;
        let second = self.ports[first.output].arrow?;
        if *source != receiver.input
            || fold.inputs != [*source]
            || fold.item != *item
            || fold.upper.is_some()
            || self.members != [root]
            || !self.products.is_empty()
            || !self.lists.is_empty()
            || !self.variants.is_empty()
            || !self.computations.is_empty()
            || !self.operations.is_empty()
            || !self.grants.is_empty()
            || !self.handled.is_empty()
            || !self.calls.is_empty()
            || !self.product_bounds.is_empty()
            || self.template.is_some()
            || !self.value_roots.is_empty()
            || !self.row_roots.is_empty()
            || self
                .ports
                .iter()
                .any(|p| p.upper.is_some() || p.lower != Bound::default())
        {
            return None;
        }
        let values = self
            .ports
            .iter()
            .enumerate()
            .flat_map(|(to, p)| p.before.iter().map(move |&from| (from, to)))
            .collect::<Vec<_>>();
        let rows = self
            .rows
            .iter()
            .enumerate()
            .flat_map(|(to, p)| p.iter().map(move |&from| (from, to)))
            .collect::<Vec<_>>();
        Some(
            format!(
                "⟨{values:?},{rows:?},{},{},{item},{},{},{},{},{},{},{},{}⟩",
                partial.input,
                second.output,
                first.input,
                second.input,
                final_call.output,
                first.latent,
                second.latent,
                receiver.latent,
                partial.latent,
                final_call.latent
            )
            .into_boxed_str(),
        )
    }
}

pub(super) fn check(prelude: &Prelude, proof: &mut String) {
    proof.push_str("namespace FoldChecks\n");
    for (i, body) in [
        "xs z f = xs.fold z f",
        "xs = xs.fold",
        "xs z f = xs.fold(z,f)",
    ]
    .into_iter()
    .enumerate()
    {
        let src = format!(
            r#"our reduce {body}
my first s =
    my b = nondet::branch()
    \x -> if b: x else: s
(reduce [1,2] 0 first).list
(reduce [1,2] 0 (\s x -> if nondet::branch(): x else: s)).list"#
        );
        let script = prelude.compile_script(src.into()).unwrap();
        let scheme = &script.schemes()[0].1;
        assert_eq!(
            scheme.to_string(),
            "'a -> 'b -> (('b | 'c) -> ['e] 'd -> ['e1] 'c) -> ['e, 'e1] ('b | 'c) where 'a: Fold(item = 'd)"
        );
        let graph = scheme.fold_report.as_deref().expect(body);
        let roots = script.run(&mut Vec::new(), 128).unwrap();
        assert_eq!(roots.len(), 2);
        writeln!(proof,"def g{i} : Fold.Report := {graph}
theorem valid{i} : g{i}.check = true := by decide +kernel
example : ({{g{i} with rows := []}}).check = false := by decide +kernel
example : ({{g{i} with values := (g{i}.item,g{i}.domain) :: g{i}.values}}).check = false := by decide +kernel
theorem contract{i} {{n : Nat}} (seed output item result : Nat → Prop)
    (outer inner target : Fresh.Effect.Row n)
    (hx : ∃ x, item x) (hz : ∃ a, seed a) (ho : ∃ a, output a) :
    let v := g{i}.valuesForced seed output item
    let q := g{i}.rowForced outer inner
    (∀ x, ¬ q g{i}.receiver x ∧ ¬ q g{i}.partialResult x) ∧
    (((∀ a, v g{i}.result a → result a) ∧ (∀ o, q g{i}.finalResult o → target o)) ↔
      ∀ f, Fold.Callback f (v g{i}.element) (v g{i}.domain) output outer inner →
        ∀ xs, (∀ x ∈ xs, item x) → ∀ a, seed a → (Fold.run f xs a).Fits target result) :=
  g{i}.execution valid{i} seed output item result outer inner target hx hz ho
#print axioms contract{i}").unwrap();
        for (j, root) in roots.iter().enumerate() {
            let actual: Vec<u64> = serde_json::from_str(root).unwrap();
            let step = if j == 0 {
                "fun a => .ask (Fresh.Effect.raw choices.pick) 0 fun b => .ret fun x => .ret (if b = 0 then x else a)"
            } else {
                "fun a => .ret fun x => .ask (Fresh.Effect.raw choices.pick) 0 fun b => .ret (if b = 0 then x else a)"
            };
            writeln!(
                proof,
                "theorem answer{i}_{j} : Collect.run choices iter.graph.mask
    (Fold.run (n := 0) ({step}) [1,2] (0 : Nat)) = .ret {actual:?} := by
  rw [Collect.run,Fresh.ScriptList.all_paths]
  rfl
#print axioms answer{i}_{j}"
            )
            .unwrap();
        }
        if i == 0 {
            check_projections(prelude, proof, graph);
        }
    }
    proof.push_str("end FoldChecks\n");
}

// Compare the source body with two independent observations: the order
// exposed by each, then every resumption of a nondeterministic step.
fn check_projections(prelude: &Prelude, proof: &mut String, graph: &str) {
    proof.push_str("def fields (i : Nat) := if i < 2 then some 0 else none\n");
    for (i, (body, plan)) in [
        (
            "f (f (f z p.right) p.left) p.right",
            ".call (.call (.call .seed 1) 0) 1",
        ),
        ("z", ".seed"),
    ]
    .into_iter()
    .enumerate()
    {
        let source = format!(
            r#"struct duo 'a {{ left:'a, right:'a }} with:
    impl Fold:
        type item = 'a
        our p.fold z f = {body}
our reduce xs z f = xs.fold z f
my p = duo {{left:1,right:2}}
(each p).list
(reduce p 0 (\s x -> if nondet::branch(): x else: s)).list"#
        );
        let script = prelude.compile_script(source.into()).unwrap();
        assert_eq!(script.schemes()[0].1.fold_report.as_deref(), Some(graph));
        let results = script.run(&mut Vec::new(), 128).unwrap();
        let [order, answers] = results.as_slice() else {
            panic!("{body}")
        };
        let order: Vec<u64> = serde_json::from_str(order).unwrap();
        let answers: Vec<u64> = serde_json::from_str(answers).unwrap();
        writeln!(proof, "def body{i} : Fold.Body := {plan}
theorem checked{i} : body{i}.check fields 0 = true := by decide +kernel
theorem order{i} : ((body{i}.lower []).map Nat.succ) = {order:?} := by decide +kernel
theorem plan{i} {{n : Nat}} (seed output item : Nat → Prop)
    (outer inner : Fresh.Effect.Row n) (get : Nat → Nat)
    (typed : ∀ i, fields i = some 0 → item (get i))
    (f : Fold.Step n Nat Nat)
    (step : Fold.Callback f (g0.valuesForced seed output item g0.element)
      (g0.valuesForced seed output item g0.domain) output outer inner)
    (a : Nat) (initial : seed a) :
    (body{i}.eval get f a).Fits (g0.rowForced outer inner g0.finalResult)
      (g0.valuesForced seed output item g0.result) :=
  g0.projected valid0 body{i} fields 0 checked{i} seed output item outer inner get typed f step a initial
theorem branch{i} : Collect.run choices iter.graph.mask
    (body{i}.eval (n := 0) Nat.succ
      (fun a => .ret fun x => .ask (Fresh.Effect.raw choices.pick) 0
        fun b => .ret (if b = 0 then x else a)) (0 : Nat)) = .ret {answers:?} := by
  rw [← Fold.Body.execute,order{i},Collect.run,Fresh.ScriptList.all_paths]
  rfl
#print axioms plan{i}
#print axioms branch{i}").unwrap();
    }
}
