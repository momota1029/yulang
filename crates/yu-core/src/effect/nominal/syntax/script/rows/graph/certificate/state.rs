//! One computation among strict value parameters. Export every latent
//! port in application order, including the ones that should be empty.
use super::*;
use crate::effect::infer::Row;
use std::fmt::Write;

impl Graph {
    pub(in super::super) fn state_report(&self, root: Id, mut ty: &Ty) -> Option<Box<str>> {
        if self.members != [root]
            || self.template.is_some()
            || !self.elements.is_empty()
            || !self.value_roots.is_empty()
            || !self.row_roots.is_empty()
        {
            return None;
        }
        let mut port = root;
        let mut stages = Vec::new();
        let mut formal = None;
        let mut returned = None;
        let mut emitted = Vec::new();
        while let Ty::Arrow(arg, row, tail) = ty {
            let arrow = self.ports[port].arrow?;
            if row.arguments.len() > 1 {
                return None;
            }
            if let Ty::Arrow(domain, latent, _) = arg.as_ref() {
                // A single call of a unit thunk introduces one latent
                // source. Hidden is extensionally the empty parent set.
                let [Atom::Import(id, grant, uses)] = latent.result.as_slice() else {
                    return None;
                };
                if port != root
                    || !row.arguments.is_empty()
                    || !latent.arguments.is_empty()
                    || !uses.is_empty()
                    || !matches!(domain.as_ref(), Ty::Output(v,b) if v.is_empty() && *b == Bound::UNIT)
                    || self.ports[arrow.input].arrow?.latent != *id
                    || self.grants.get(id).cloned().unwrap_or_default() != *grant
                {
                    return None;
                }
                let allowed: &[u64] = match &grant.permission {
                    Permission::Only(xs) => xs,
                    Permission::Hidden => &[],
                    Permission::Glob => return None,
                };
                formal = Some((*id, allowed));
            } else if !matches!(arg.as_ref(), Ty::Input(..) | Ty::List(..)) {
                return None;
            } else if let Some((id, grant)) = row.arguments.first() {
                let Permission::Only(allowed) = &grant.permission else {
                    return None;
                };
                if formal.is_some()
                    || self.computations.get(&arrow.input) != Some(id)
                    || self.grants.get(id) != Some(grant)
                {
                    return None;
                }
                formal = Some((*id, allowed));
            } else if self.computations.contains_key(&arrow.input)
                || !matches!(arg.as_ref(), Ty::Input(_, Some(t)) if *t == Bound::scalar(Base::Int))
            {
                return None;
            }
            if matches!(tail.as_ref(), Ty::Arrow(..)) && !row.result.is_empty() {
                return None;
            }
            for atom in &row.result {
                match atom {
                    Atom::Return(id, Transport::Call, excluded, None) if returned.is_none() => {
                        returned = Some((*id, excluded))
                    }
                    Atom::Op(op, None) => emitted.push((op.parent, op.op)),
                    _ => return None,
                }
            }
            stages.push(arrow.latent);
            port = arrow.output;
            ty = tail;
        }
        let (action, allowed) = formal?;
        let (id, excluded) = returned?;
        let result = stages.pop()?;
        if id != action {
            return None;
        }
        let starts: Vec<_> = self
            .operations
            .iter()
            .map(|(i, op)| (*i, (op.parent, op.op)))
            .collect();
        let edges = self.report_edges();
        Some(format!(
            "⟨{action},{stages:?},{result},{edges:?},{starts:?},{allowed:?},{excluded:?},{emitted:?}⟩"
        ).into_boxed_str())
    }
}

pub(super) fn check(prelude: &Prelude, proof: &mut String) {
    proof.push_str("namespace StateChecks\n");
    proof.push_str(OBSERVER);
    let cases = [
        ("k n", "k n", "99"),
        (
            "h(k 1, n*10+1) + h(k 2, n*10+2) + n",
            "h(n*10+1, k 1) + h(n*10+2, k 2) + n",
            "n",
        ),
        ("ask::get()", "ask::get()", "99"),
        ("n", "n", "99"),
        ("h(k n, n+1) + k 7", "h(n+1, k n) + k 7", "n"),
    ];
    for (i, (arm, stored_arm, value)) in cases.into_iter().enumerate() {
        let src = format!(
            "act ask:
    our get: () -> int
our h(x: [ask] _, n: int) = catch x:
    ask::get(), k -> {arm}
    v -> {value}
our get () = ask::get()
my outer(x: [ask] _) = catch x: ask::get(), j -> {{say 1; outer (j 22)}}
outer (h(ask::get()+ask::get(),2))"
        );
        let script = prelude
            .compile_script(src.as_str().into())
            .unwrap_or_else(|err| panic!("{src}\n{err:?}"));
        let schemes = script.schemes();
        let graph = schemes[0]
            .1
            .state_report
            .as_ref()
            .unwrap_or_else(|| panic!("{src}\n{:?}", schemes[0]));
        let row = schemes[1]
            .1
            .activate(&[], &[Row::new()])
            .unwrap()
            .steps
            .remove(0);
        assert_eq!(row.len(), 1);
        let m = row.into_iter().next().unwrap();
        let get = (m.parent, m.op);
        let mut out = Vec::new();
        let roots = script.run(&mut out, 128).unwrap();
        let [v] = roots.as_slice() else {
            panic!("{src}")
        };
        let v = v.parse::<u64>().unwrap();
        let forwarded = match out.as_slice() {
            b"" => false,
            b"1\n" => true,
            _ => panic!("{src}"),
        };
        // Evaluate the initial state in the partial application so the
        // stored proof below checks one shared row across two SCCs.
        let stored_src = format!(
            "act ask:
    our get: () -> int
our h(n: int, x: [ask] _) = catch x:
    ask::get(), k -> {stored_arm}
    v -> {value}
act other:
    our read: () -> int
our read () = other::read()
our saved = h (1+1)
our invoke () = saved (ask::get()+ask::get())
our alias = saved
our peer () = alias (other::read())
my outer(x: [ask] _) = catch x: ask::get(), j -> {{say 1; outer (j 22)}}
outer (invoke ())"
        );
        let stored = prelude.compile_script(stored_src.as_str().into()).unwrap();
        let mut events = Vec::new();
        assert_eq!(stored.run(&mut events, 128).unwrap(), roots);
        assert_eq!(events, out);
        let [
            (_, h),
            (_, read),
            (_, saved),
            (_, invoke),
            (_, alias),
            (_, peer),
        ] = stored.schemes()
        else {
            panic!("{stored_src}")
        };
        let stored_graph = h.state_report.as_ref().unwrap();
        let mut actual = invoke.activate(&[], &[Row::new()]).unwrap().steps.remove(0);
        let foreign = read.activate(&[], &[Row::new()]).unwrap().steps.remove(0);
        assert_eq!(foreign.len(), 1);
        assert_eq!(
            peer.activate(&[], &[Row::new()]).unwrap().steps,
            std::slice::from_ref(&actual)
        );
        assert_eq!(
            alias
                .activate(&[], std::slice::from_ref(&foreign))
                .unwrap()
                .steps,
            std::slice::from_ref(&actual)
        );
        assert_eq!(
            saved
                .activate(&[], &[Row::from([m.clone()])])
                .unwrap()
                .steps,
            std::slice::from_ref(&actual)
        );
        let other = foreign.into_iter().next().unwrap();
        assert!(actual.remove(&other));
        let read = (other.parent, other.op);
        assert_ne!(get, read);
        assert!(actual.is_empty() || actual == Row::from([m]));
        let residual = !actual.is_empty();
        writeln!(proof, "def pair{i} : StateRows.Report × StateRows.Source.Decl := {graph}
def g{i} := pair{i}.1
def h{i} := pair{i}.2
def get{i} := key {get:?}
example : key h{i}.op = get{i} := by rfl
theorem graph{i} : g{i}.check = true := by decide +kernel
example : ({{g{i} with earlier := [g{i}.result]}}).check = false := by decide +kernel
example : ({{g{i} with excluded := if g{i}.excluded.isEmpty then [{get:?}] else []}}).check = false := by decide +kernel
example : ({{g{i} with emitted := if g{i}.emitted.isEmpty then [{get:?}] else []}}).check = false := by decide +kernel
theorem arms{i} : h{i}.check g{i} = true := by decide +kernel
theorem precise{i} : h{i}.precise g{i} = true := by decide +kernel
theorem minimal{i} {{n : Nat}} (input target : Row n) (s : Nat) :
    (∀ x, h{i}.live g{i} input x → target x) ↔
      ∀ t, safe input t → safe target (h{i}.interpret g{i} s t) :=
  h{i}.least g{i} graph{i} precise{i} input target s
theorem run{i} {{n : Nat}} (q : Row n) (t : Trace n Nat) (s : Nat) (ht : safe q t) :
    safe (g{i}.forced g{i}.result q) (h{i}.interpret g{i} s t) :=
  h{i}.execution g{i} graph{i} arms{i} q s t ht
theorem answer{i} : observe get{i} (h{i}.interpret g{i} 2 (twice get{i})) =
    some ({forwarded},{v}) := by rfl
def saved{i} : StateRows.Report × StateRows.Source.Decl := {stored_graph}
theorem savedGraph{i} : saved{i}.1.check = true := by decide +kernel
theorem savedArms{i} : saved{i}.2.check saved{i}.1 = true := by decide +kernel
example : saved{i}.2 = h{i} := by rfl
theorem use{i} {{n : Nat}} {{ι : Type}} (rows : ι → Row n) (i : ι) (s : Nat)
    (t : Trace n Nat) (ht : safe (rows i) t) :
    safe (saved{i}.1.forced saved{i}.1.result (shared rows)) (saved{i}.2.interpret saved{i}.1 s t) :=
  saved{i}.2.stored saved{i}.1 savedGraph{i} savedArms{i} rows i s t ht
theorem residual{i} (x : Mark 0) :
    saved{i}.1.forced saved{i}.1.result (fun o => o = raw get{i} ∨ o = raw (key {read:?})) x ↔
      ({residual} = true ∧ x = raw get{i}) ∨ x = raw (key {read:?}) := by
  rw [StateRows.Report.exact _ savedGraph{i}]
  have distinct : (raw (key {read:?}) : Mark 0) ≠ raw get{i} := by
    intro eq
    have := congrArg Mark.key eq
    contradiction
  have keep : (x = raw (key {read:?}) ∧ x ≠ raw get{i}) ↔ x = raw (key {read:?}) :=
    ⟨And.left,fun e => ⟨e,fun h => distinct (e.symm.trans h)⟩⟩
  simp [StateRows.Report.projected,saved{i},get{i},key] at keep ⊢
  all_goals simp [or_and_right]
  all_goals first | exact keep | exact (or_congr (and_iff_left_of_imp keep) Iff.rfl).trans or_comm
theorem savedAnswer{i} : observe get{i} (saved{i}.2.interpret saved{i}.1 2 (twice get{i})) =
    some ({forwarded},{v}) := by rfl
#print axioms use{i}
#print axioms minimal{i}
#print axioms residual{i}
#print axioms savedAnswer{i}
#print axioms run{i}
#print axioms answer{i}").unwrap();
    }
    // Changing the arm without changing the graph must be detected too.
    proof.push_str(
        "example : ({h1 with arm := .bare .state}).check g1 = false := by decide +kernel
example : ({h3 with arm := .send h3.op}).check g3 = false := by decide +kernel
-- h2 sends get from its arm. A protected get cannot activate it.
def hidden : Mark 1 := protect (raw get2)
theorem shield :
    let input : Row 1 := fun x => x = hidden
    g2.forced g2.result input (raw get2) ∧
    (∀ x, h2.live g2 input x ↔ x = hidden) := by
  dsimp only
  have miss (j : Key) : hidden ≠ raw j :=
    protected_ne (s := fun _ _ => True) (a := 0) ⟨_,True.intro,rfl⟩ j
  rw [StateRows.Report.exact _ graph2]
  refine ⟨.inr ⟨get2,by decide +kernel,rfl⟩,fun x => ⟨?_,?_⟩⟩
  · rintro (⟨hx,_⟩ | ⟨⟨hx,_⟩,_⟩)
    · exact hx
    · exact False.elim (miss _ hx.symm)
  · rintro rfl
    exact .inl ⟨rfl,fun j _ => miss j⟩
#print axioms shield
end StateChecks\n",
    );
}

#[test]
fn calling_a_peer_with_the_same_argument_shape_is_not_reinstallation() {
    let src = "act ask:
    our get: () -> int
our peer(x: [ask] _, n: int) = catch x:
    ask::get(), k -> peer(k n, n+1)
    v -> n
our other(x: [ask] _, n: int) = catch x:
    ask::get(), k -> peer(k n, n+1)
    v -> n";
    let script = Prelude::standard()
        .unwrap()
        .compile_script(src.into())
        .unwrap();
    let schemes = script.schemes();
    assert_eq!(schemes.len(), 2);
    assert!(schemes[0].1.state_report.is_some());
    assert!(schemes[1].1.state_report.is_none());
}

const OBSERVER: &str = r#"open Fresh.Effect StateRows
def twice (get : Key) : Trace 0 Nat :=
  .ask (raw get) 0 fun a => .ask (raw get) 0 fun b => .ret (a+b)
def observe (get : Key) : Trace 0 Nat → Option (Bool × Nat)
  | .ret v => some (false,v)
  | .ask op _ k =>
    if op = raw get then match k 22 with
      | .ret v => some (true,v)
      | .ask .. => none
    else none
"#;
