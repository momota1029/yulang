//! Check both the library definition and the projections at a call
//! site. Only the item slice and the signed row are certified here.
use super::*;
use crate::effect::infer::Row;
use std::fmt::Write;

impl Graph {
    pub(in super::super) fn loop_report(
        &self,
        root: Id,
        ty: &Ty,
        elements: &[Element],
    ) -> Option<Box<str>> {
        let [fold] = elements else { return None };
        let Ty::Arrow(_, _, tail) = ty else {
            return None;
        };
        let Ty::Arrow(step, row, _) = &**tail else {
            return None;
        };
        let Ty::Arrow(_, callback, _) = &**step else {
            return None;
        };
        let [Atom::Import(action, grant, _)] = callback.result.as_slice() else {
            return None;
        };
        let allowed: &[u64] = match &grant.permission {
            Permission::Only(ids) => ids,
            Permission::Hidden => &[],
            Permission::Glob => return None,
        };
        let [Atom::Return(id, Transport::Call, excluded, None)] = row.result.as_slice() else {
            return None;
        };
        let xs = self.ports[root].arrow?;
        let second = self.ports[xs.output].arrow?;
        let cb = self.ports[second.input].arrow?;
        if fold.key.is_some()
            || id != action
            || fold.inputs != [xs.input]
            || fold.upper.is_some()
            || self.members != [root]
            || !self.operations.is_empty()
            || !self.value_roots.is_empty()
            || !self.row_roots.is_empty()
            || self.template.is_some()
        {
            return None;
        }
        let input = fold.item;
        let item = cb.input;
        let mut plain = true;
        let mut values = Vec::new();
        visit(
            item,
            |i| &self.ports[i].before,
            |to| {
                let p = &self.ports[to];
                plain &= self.leaf(to)
                    && !self.product_bounds.contains_key(&to)
                    && p.upper.is_none()
                    && p.lower == Bound::default();
                values.extend(p.before.iter().map(|&from| (from, to)));
            },
        );
        let result = second.latent;
        let rows = self.report_edges();
        plain.then(|| {
            format!(
                "⟨{action},{result},{rows:?},{input},{item},{values:?},{allowed:?},{excluded:?}⟩"
            )
            .into_boxed_str()
        })
    }
}

pub(super) fn check(prelude: &Prelude, proof: &mut String) {
    proof.push_str("namespace ForChecks\n");
    proof.push_str(OBSERVER);
    let mut driver = prelude.driver().unwrap();
    driver.attached.open_fold();
    driver.load_flow().unwrap();
    let family = driver.loops.as_ref().unwrap();
    let def = family.runner.row_definition().unwrap();
    let scheme = def.inferred.get().unwrap();
    record(proof, 0, scheme, &family.keys());
    for (i, visit) in [
        "xs (f: _ -> [loop] _) = loop::for_in xs f",
        "xs (f: _ -> [loop] _) =\n    for x in xs: f x",
        "xs f = loop::for_in xs f",
        "xs f =\n    for x in xs: f x",
    ]
    .into_iter()
    .enumerate()
    {
        let mut src = format!(
            "our visit {visit}\nour stop () = last\nour skip () = next\nour retry () = redo"
        );
        add_run(&mut src);
        let script = prelude.compile_script(src.into()).unwrap();
        let schemes = script.schemes();
        let keys = schemes[1..]
            .iter()
            .map(|(_, f)| {
                let row = f.activate(&[], &[Row::new()]).unwrap().steps.remove(0);
                assert_eq!(row.len(), 1);
                let mark = row.into_iter().next().unwrap();
                (mark.parent, mark.op)
            })
            .collect::<Vec<_>>();
        let id = i + 1;
        record(proof, id, &schemes[0].1, &keys);
        let mut stdout = Vec::new();
        let roots = script.run(&mut stdout, 128).unwrap();
        let [root] = roots.as_slice() else {
            panic!("{visit}")
        };
        let count = root.parse::<u64>().unwrap();
        let events: Vec<u64> = std::str::from_utf8(&stdout)
            .unwrap()
            .lines()
            .map(|line| line.parse().unwrap())
            .collect();
        writeln!(proof,
          "theorem answer{id} : observe g{id} ops{id} = ({events:?},some {count}) := by decide +kernel
#print axioms answer{id}").unwrap();
    }
    proof.push_str("end ForChecks\n");
}

// The observer counts visits and records each output, including zero
// on fallthrough. Zero as a *result* identifies a redo forwarded to
// the caller. Fuel exhaustion cannot pass for a forwarded operation.
const OBSERVER: &str = r#"open Fresh.Effect Yulang.LoopEffects
def stepIO : Yulang.SignatureRequests.Signature Fresh.Effect.Key :=
  ⟨fun _ => Nat, fun _ => Nat⟩
def exampleLoop (g : CollectorCheck.Report) (s : ForIn.Ops) :
    Machine 1 stepIO Nat (List Nat) Nat Nat Unit where
  nextItem
    | [] => none
    | i::rest => some (i,rest)
  body i :=
    let weight := fun k => (ForIn.encode (n := 0) g s (raw k)).weights
    .request ⟨.external ⟨0,0⟩, fun _ => 0⟩ i fun (count : Nat) =>
      if count < 3 then .request ⟨.redo,weight s.restart⟩ () Empty.elim
      else if i = 2 then .request ⟨.next,weight s.advance⟩ () Empty.elim
      else if i = 4 then .request ⟨.last,weight s.stop⟩ () Empty.elim
      else .request ⟨.external ⟨0,0⟩,fun _ => 0⟩ (0 : Nat) (fun _ => .pure ())
  interpret _ (v : Nat) st :=
    let next := if v = 0 then st else st + 1
    some ⟨next,next,v⟩
def observe (g : CollectorCheck.Report) (s : ForIn.Ops) :=
  let result := (exampleLoop g s).run 30 ⟨0,.pull [1,2,3,4,5]⟩
  (result.trace, match result.outcome with
    | .returned count _ => some count
    | .blocked ⟨_,.body _ _ (.request ⟨.redo,_⟩ _ _)⟩ => some 0
    | _ => none)
"#;

fn add_run(src: &mut String) {
    src.push_str(
        r#"
my go () =
    my $n = 0
    my step x =
        &n = $n + 1
        say x
        if $n < 3: redo
        if x == 2: next
        if x == 4: last
        say 0
    visit (1..5) step
    $n
catch go():
    loop::redo(), _ -> 0
    loop::last(), _ -> 91
    loop::next(), _ -> 92
    n -> n"#,
    );
}

fn record(proof: &mut String, i: usize, scheme: &Scheme, ops: &[Key]) {
    let [stop, advance, restart] = ops else {
        panic!("three loop operations")
    };
    let graph = scheme
        .loop_report
        .as_deref()
        .unwrap_or_else(|| panic!("loop graph {i}: {scheme:?}"));
    writeln!(
        proof,
        "def g{i} : CollectorCheck.Report := {graph}
def ops{i} : ForIn.Ops := ⟨key {stop:?},key {advance:?},key {restart:?}⟩
theorem ok{i} : ForIn.check g{i} ops{i} = true := by decide +kernel
example : ForIn.check ({{g{i} with rows := []}}) ops{i} = false := by decide +kernel
example : ForIn.check g{i} ({{ops{i} with advance := ops{i}.stop}}) = false := by decide +kernel
theorem residual{i} {{n : Nat}} (q : Fresh.Effect.Row n) (x : Fresh.Effect.Mark n) :
    g{i}.forced q x ↔ q x ∧ ¬ Yulang.Directed.Capturable Yulang.LoopEffects.handled
      (ForIn.encode g{i} ops{i} x) :=
  ForIn.residual g{i} ops{i} ok{i} q x
#print axioms residual{i}"
    )
    .unwrap();
}
