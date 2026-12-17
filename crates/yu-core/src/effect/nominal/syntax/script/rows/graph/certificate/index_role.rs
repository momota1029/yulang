//! §3.2 and §6.3. Compare a two-input demand before and after a use.
//! Render only the plain inclusion fragment of ScriptIndexRole.
use super::*;
use crate::effect::infer::Row;
use std::fmt::Write;

impl Graph {
    pub(in super::super) fn index_report(
        &self,
        root: Id,
        elements: &[Element],
    ) -> Option<Box<str>> {
        let ([(owner, Some(selector), item)], [demand]) = (self.elements.as_slice(), elements)
        else {
            return None;
        };
        let arg = selector.port;
        let first = self.ports[root].arrow?;
        let last = self.ports[first.output].arrow?;
        let xs = self.ports[first.input].arrow?;
        let key = self.ports[last.input].arrow?;
        let input = demand.key.as_ref()?;
        if input.declaration != selector.declaration {
            return None;
        }
        let unit = |id: Id| {
            self.ports[id]
                .before
                .iter()
                .any(|&from| self.ports[from].lower == Bound::UNIT)
        };
        if demand.inputs != [xs.output]
            || demand.lower != Bound::NEVER
            || input.vars != [key.output]
            || input.lower != Bound::NEVER
            || demand.item != *item
            || demand.upper.is_some()
            || self.members != [root]
            || !self.products.is_empty()
            || !self.lists.is_empty()
            || !self.variants.is_empty()
            || !self.computations.is_empty()
            || !self.operations.is_empty()
            || !self.grants.is_empty()
            || !self.handled.is_empty()
            || !self.product_bounds.is_empty()
            || self.template.is_some()
            || !self.value_roots.is_empty()
            || !self.row_roots.is_empty()
            || !self.operators.is_empty()
            || !self.displays.is_empty()
            || self
                .calls
                .values()
                .any(|(_, mask)| *mask != Permission::Glob)
            || !unit(xs.input)
            || !unit(key.input)
            || self
                .ports
                .iter()
                .any(|p| p.upper.is_some() || !matches!(p.lower, Bound::NEVER | Bound::UNIT))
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
                "⟨{values:?},{rows:?},{},{},{owner},{arg},{item},{},{},{},{},{}⟩",
                xs.output,
                key.output,
                last.output,
                xs.latent,
                key.latent,
                first.latent,
                last.latent
            )
            .into_boxed_str(),
        )
    }
}

pub(super) fn check(prelude: &Prelude, proof: &mut String) {
    proof.push_str(
        "namespace IndexChecks
open Fresh.Effect
def outside (op : Mark 0) : Fatal.Run 0 Nat → Option Nat
  | .ret (.ok x) => some x
  | .ret (.error _) => none
  | .ask o _ k => if o = op then outside op (k 1) else none
def once (op : Mark 0) : Fatal.Run 0 Int :=
  .ask op 0 fun i => Fatal.value (Int.ofNat i)
",
    );
    for (i, src) in [
        "our via f g=(f())[g()]",
        "our via f g=(f()).index (g())",
        "my at xs i=xs[i]\nour via f g=at (f ()) (g ())",
    ]
    .into_iter()
    .enumerate()
    {
        let src = format!("use std::list::*\n{src}");
        let open = prelude.compile_script(src.as_str().into()).unwrap();
        let scheme = &open.schemes()[0].1;
        assert_eq!(
            scheme.to_string(),
            "(() -> ['e] 'a) -> (() -> ['e1] 'b) -> ['e, 'e1] 'c where 'a: Index('b, value = 'c)"
        );
        let graph = scheme.index_report.as_deref().expect(&src);
        let script = prelude
            .compile_script(
                format!(
                    "{src}
act get:
    our key: () -> int
my nums ()=[7,9]
my ix ()=get::key()
my ix2 ()={{my _=get::key();get::key()}}
our h (x:[get] int)=catch x: get::key(), k -> k 0 + k 1
our run ()=h (via nums ix)
our again ()=h (via nums ix2)
my outside(x:[get] int)=catch x: get::key(),k -> outside (k 1)
run()
outside (again())"
                )
                .into(),
            )
            .unwrap();
        assert_eq!(script.schemes()[0].1.index_report.as_deref(), Some(graph));
        let schemes = script.schemes();
        assert_eq!(schemes[1].1.to_string(), "int ['r[get]] -> ['r] int");
        let result = |j: usize| {
            schemes[j]
                .1
                .activate(&[], &[Row::new()])
                .unwrap()
                .steps
                .remove(0)
        };
        let row = result(2);
        assert_eq!(row.len(), 1);
        assert_eq!(row, result(3));
        assert_eq!(
            schemes[1]
                .1
                .activate(&[], std::slice::from_ref(&row))
                .unwrap()
                .steps,
            std::slice::from_ref(&row)
        );
        let mark = row.iter().next().unwrap();
        let pair = (mark.parent, mark.op);
        let roots = script.run(&mut Vec::new(), 256).unwrap();
        assert_eq!(roots, ["16", "18"]);
        let first = roots[0].parse::<u64>().unwrap();
        let second = roots[1].parse::<u64>().unwrap();
        writeln!(proof,"def g{i} : Index.Report := {graph}
theorem valid{i} : g{i}.check = true := by decide +kernel
example : ({{g{i} with key := g{i}.xs}}).check = false := by decide +kernel
example : ({{g{i} with partialRow := g{i}.finalRow}}).check = false := by decide +kernel
theorem eligible{i} {{α : Type}} (catalog : (α → Prop) → (α → Prop) → (α → Prop) → Prop)
    (xs key out : α → Prop) :
    (∃ u k v, catalog u k v ∧ g{i}.accepts xs key u k v out) ↔
    ∃ u k v, catalog u k v ∧ Index.Report.Sub xs u ∧ Index.Report.Sub key k ∧ Index.Report.Sub v out :=
  g{i}.reopen valid{i} catalog xs key out
theorem read{i} {{α : Type}} {{n : Nat}} (xs key owner arg item out : α → Prop)
    (left right target : Fresh.Effect.Row n) :
    (g{i}.accepts xs key owner arg item out ∧
      (∀ o, g{i}.forced left right g{i}.finalRow o → target o)) ↔
    Index.Report.Sub xs owner ∧ Index.Report.Sub key arg ∧ ListFlow.Reads item left right target out :=
  g{i}.list valid{i} xs key owner arg item out left right target
theorem shallow{i} {{n : Nat}} (op : Mark n) (left right target : Row n) (item out : Nat → Prop) :
    Index.Observes op left right target item out ↔
      (∀ o, g{i}.forced left right g{i}.finalRow o → target o) ∧
      Index.Report.Sub item out ∧
      (g{i}.forced left right g{i}.finalRow op → ∀ x y, item x → item y → out (x+y)) :=
  g{i}.twoShot valid{i} op left right target item out
def mark{i} : Mark 0 := raw (key {pair:?})
theorem answer{i} : Index.twice mark{i} (ListFlow.read (Fatal.value [7,9]) (once mark{i})) =
    Fatal.value {first} := by rfl
theorem again{i} : outside mark{i} (Index.twice mark{i}
    (ListFlow.read (Fatal.value [7,9]) (.ask mark{i} 0 fun _ => once mark{i}))) =
    some {second} := by rfl
#print axioms shallow{i}
#print axioms answer{i}
#print axioms again{i}
#print axioms eligible{i}
#print axioms read{i}").unwrap();
    }
    proof.push_str("end IndexChecks\n");
    attached_calls(prelude, proof);
    associated_rows(prelude, proof);
}

fn attached_calls(prelude: &Prelude, proof: &mut String) {
    proof.push_str("namespace AttachedChecks\nopen Fresh.Effect Fresh.Interval Impl.Program\n");
    for (i, source) in [
        "our via f g=(f()).pick (g())",
        "my at x k=x.pick k\nour via f g=at (f()) (g())",
        "mod methods:\n    pub via f g=(f()).pick (g())\nuse methods::via",
    ]
    .into_iter()
    .enumerate()
    {
        let src = format!(
            "role Pick 'r 'k:
    type answer
    our r.pick: 'k -> answer
{source}"
        );
        let open = prelude.compile_script(src.as_str().into()).unwrap();
        let scheme = &open.schemes()[0].1;
        assert_eq!(
            scheme.to_string(),
            "(() -> ['e] 'a) -> (() -> ['e1] 'b) -> ['e, 'e1] 'c where 'a: Pick('b, answer = 'c)"
        );
        let graph = scheme.index_report.as_deref().expect(&src);
        let closed = prelude
            .compile_script(
                format!(
                    "{src}
struct pair 'a 'b {{right:'b,left:'a}} with:
    impl Pick int:
        type answer='a
        our p.pick _=p.left
    impl Pick bool:
        type answer='b
        our p.pick _=p.right
my nums ()=pair {{left:7,right:false}}
my ix ()=1
my yes ()=true
our run ()=(via nums ix,via nums yes)
run()"
                )
                .into(),
            )
            .unwrap();
        assert_eq!(closed.schemes()[0].1.index_report.as_deref(), Some(graph));
        assert_eq!(closed.schemes()[1].1.to_string(), "() -> (int, bool)");
        assert_eq!(closed.run(&mut Vec::new(), 64).unwrap(), ["(7, false)"]);
        writeln!(proof,"def g{i} : Index.Report := {graph}
theorem valid{i} : g{i}.check = true := by decide +kernel
theorem field{i} {{n : Nat}} {{A : Type}} {{p : Impl.Program}} {{v : Center.Declarations}}
    {{r k j : Nat}} {{owner key : Named.Value}} {{m : Impl.Method}} {{d : Where.Dictionary}}
    {{xs arg out : Named.Value → Prop}} {{left right target : Row n}}
    {{fields : Nat → Option Named.Term}} {{slots : Nat → Option A}} {{typed : A → Named.Value → Prop}}
    (mem : m ∈ (p.roles r).methods) (sig : m.ty = signature k)
    (call : g{i}.Call p v r k owner key d xs arg out left right target)
    (ok : Projection.check (p.registry.rule d.impl) k (fields j) = true)
    (ready : ∀ σ, (p.registry.rule d.impl).head.apply σ = attached r owner key →
      Projection.Fits typed fields slots σ) :
    (∃ x t, slots j = some x ∧ typed x t ∧ out t) ∧
    (∀ o, join left right o → target o) :=
  Index.Report.read_field valid{i} mem sig call ok ready
#print axioms field{i}").unwrap();
    }
    proof.push_str("end AttachedChecks\n");
}

// Check the two graphs independently. The declaration is verified before
// and without any knowledge of the chosen instantiation at the call site.
fn associated_rows(prelude: &Prelude, proof: &mut String) {
    proof.push_str("namespace MethodChecks\nopen Fresh.Effect Fresh.Interval Impl.Program\n");
    for (i, source) in [
        "our via f g=(f()).pick (g())",
        "my at x k=x.pick k\nour via f g=at (f()) (g())",
    ]
    .into_iter()
    .enumerate()
    {
        let src = format!(
            "act ask:
    our get: () -> bool
role Pick 'c 'k:
    type answer
    type effects
    our c.pick: 'k -> [effects] answer
{source}"
        );
        let open = prelude.compile_script(src.as_str().into()).unwrap();
        let scheme = &open.schemes()[0].1;
        let report = scheme.index_report.as_deref().expect(&src);
        let [(0, origin)] = scheme
            .elements
            .iter()
            .next()
            .unwrap()
            .key
            .as_ref()
            .unwrap()
            .rows
            .as_slice()
        else {
            panic!("{src}");
        };
        let closed = prelude
            .compile_script(
                format!(
                    "{src}
struct duo 'a {{left:'a,right:'a}} with:
    impl Pick bool:
        type answer='a
        type effects=[ask]
        our p.pick flag=if ask::get(): p.left else: p.right
my pair ()=duo {{left:4,right:5}}
my flag ()=false
our work ()=via pair flag
our h (a:[ask] int)=catch a: ask::get(), k -> k true + k false
h (work())"
                )
                .into(),
            )
            .unwrap();
        assert_eq!(closed.schemes()[0].1.index_report.as_deref(), Some(report));
        assert_eq!(closed.schemes()[1].1.to_string(), "() -> [ask] int");
        assert_eq!(closed.run(&mut Vec::new(), 128).unwrap(), ["9"]);
        let [body] = closed.method_reports.as_slice() else {
            panic!("reports: {:?}", closed.method_reports);
        };
        writeln!(proof,"def g{i} : Index.Report := {report}
def b{i} : MethodBody := {body}
theorem body{i} : b{i}.check = true := by decide +kernel
example : ({{b{i} with declared := []}}).check = false := by decide +kernel
theorem valid{i} : MethodBody.rowCheck g{i} {origin} = true := by decide +kernel
example : MethodBody.rowCheck g{i} g{i}.partialRow = false := by decide +kernel
theorem stage{i} {{n : Nat}} (left right : Row n) :
    (∀ o, ¬MethodBody.forced g{i} {origin} left right (MethodBody.offers b{i}.declared) g{i}.partialRow o) ∧
    MethodBody.forced g{i} {origin} left right (MethodBody.offers b{i}.declared) g{i}.finalRow =
      join (join left right) (MethodBody.offers b{i}.declared) :=
  MethodBody.row_exact valid{i} left right _
theorem call{i} {{n : Nat}} {{A : Type}} {{p : Impl.Program}} {{v : Center.Declarations}}
    {{r k label : Nat}} {{owner key : Named.Value}} {{m : Impl.Method}} {{d : Where.Dictionary}}
    {{xs arg out : Named.Value → Prop}} {{left right target : Row n}}
    {{typed : A → Named.Value → Prop}} {{f h : Trace n A}} {{body : A → A → Trace n A}}
    (table : Nat → Nat → Option (List Key))
    (mem : m ∈ (p.roles r).methods) (sig : m.ty = signature k)
    (call : g{i}.Call p v r k owner key d xs arg out left right target)
    (entry : table d.impl label = some b{i}.declared)
    (upper : Index.Report.Sub (MethodBody.forced g{i} {origin} left right
      (MethodBody.offers b{i}.declared) g{i}.finalRow) target)
    (receiver : f.Fits left (fun x => ∃ t, xs t ∧ typed x t))
    (argument : h.Fits right (fun x => ∃ t, arg t ∧ typed x t))
    (run : ∀ x y t, typed x owner → typed y key → d.answer k = some t →
      ∃ other port, b{i}.scope.Solution b{i}.edges (fun a => typed a t) other port ∧
        (body x y).Fits (MethodBody.offers b{i}.sent) (port b{i}.result)) :
    (f.bind fun x => h.bind (body x)).Fits target (fun a => ∃ t, out t ∧ typed a t) :=
  b{i}.invoke body{i} (by decide +kernel) mem sig call
    ((b{i}.registered table valid{i} mem sig call entry).2.mp upper) receiver argument run
#print axioms stage{i}
#print axioms call{i}").unwrap();
    }
    proof.push_str("end MethodChecks\n");
}
