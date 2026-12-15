//! Read the actual update sequence before projection erases the
//! distinction between a join and a sequential pair of occurrences.
use super::super::families::count::Projection;
use super::*;
use std::fmt::Write;
mod bodies;
mod guards;
mod replay;
mod shots;

impl Projection {
    pub(in super::super) fn report(&self, g: &Graph, root: Id, ty: &Ty) -> Option<Box<str>> {
        let (key, w) = self.witness.as_ref()?;
        let a = g.ports[root].arrow?;
        let Ty::Arrow(_, row, _) = ty else {
            return None;
        };
        let index = row
            .result
            .iter()
            .position(|atom| matches!(atom,Atom::Op(op, None) if (op.parent,op.op)==*key))?;
        if g.members != [root]
            || g.handled.values().any(|ops| ops.contains(key))
            || !g.exits.is_empty()
        {
            return None;
        }
        let gates = self.gates(g, &w.seeds);
        let visit = self.visit.as_ref().map_or_else(
            || "none".to_owned(),
            |(i, gate, v)| {
                format!(
                    "some ⟨[{}],{:?},{i},{gate},{}⟩",
                    self.gates(g, &v.seeds),
                    v.steps,
                    g.repeated.contains(gate)
                )
            },
        );
        Some(
            format!(
                "⟨[{gates}],{:?},{},{},{},{visit},{key:?}⟩",
                w.steps,
                a.latent,
                w.values[a.latent],
                row.repeated.contains(&index)
            )
            .into(),
        )
    }

    fn gates(&self, g: &Graph, seeds: &[u8]) -> String {
        let mut gates = String::new();
        for (i, xs) in self.inputs.iter().enumerate() {
            if i != 0 {
                gates.push(',');
            }
            write!(
                gates,
                "⟨{i},{},{},{},{xs:?}⟩",
                seeds[i],
                g.choices.contains(&i),
                g.repeated.contains(&i)
            )
            .unwrap();
        }
        gates
    }
}

pub(super) fn check(prelude: &Prelude, proof: &mut String) {
    proof.push_str(
        "
namespace MultiplicityChecks
open Fresh.ScriptSuffix.Multiplicity
structure Visit where
  gates : List Gate
  steps : List (Nat × Nat)
  action : Nat
  gate : Nat
  repeated : Bool
structure Report where
  gates : List Gate
  steps : List (Nat × Nat)
  row : Nat
  count : Nat
  many : Bool
  visit : Option Visit
  operation : Nat × Nat
",
    );
    let prefix = "act channel 'a:
    our ask: () -> 'a
my inner(a:[channel _] _) = catch a: channel::ask(),k -> k 1
my outer(a:[channel _] _) = catch a: channel::ask(),k -> outer(k 7)
";
    let read = "say (channel::ask())";
    for (i, (body, arg, n)) in [
        (format!("if b: {read} else: {read}"), "true", 1),
        (
            format!("case b: true -> {read}, false -> {read}"),
            "false",
            1,
        ),
        (format!("{{{read}; {read}}}"), "false", 2),
        (format!("\n    for x in b: {read}\n    ()"), "[1,2,3]", 3),
        (format!("b.fold () (\\s x -> {read})"), "[1,2,3]", 3),
        (
            format!("b.fold () (\\s -> {{ {read}; \\x -> ()}})"),
            "[1,2,3]",
            3,
        ),
        (
            format!("if b==0: () else:\n    {read}\n    work (b-1)"),
            "3",
            3,
        ),
        (
            format!("if b: {read} else:\n    {read}\n    {read}"),
            "false",
            2,
        ),
        (
            format!("if b: {read} else:\n    {read}\n    {read}"),
            "true",
            1,
        ),
    ]
    .into_iter()
    .enumerate()
    {
        let src = format!("{prefix}our work b = {body}");
        let open = prelude.compile_script(src.as_str().into()).unwrap();
        let work = &open.schemes()[0].1;
        let report = work
            .multiplicity_report
            .as_deref()
            .unwrap_or_else(|| panic!("{src} {work:?}"));
        let code = prelude
            .compile_script(format!("{src}\nouter(inner(work {arg}))").into())
            .unwrap();
        assert_eq!(
            code.schemes()[0].1.multiplicity_report.as_deref(),
            Some(report)
        );
        let mut out = Vec::new();
        assert_eq!(code.run(&mut out, 128).unwrap(), ["()"]);
        let replies: Vec<u64> = std::str::from_utf8(&out)
            .unwrap()
            .lines()
            .map(|s| s.parse().unwrap())
            .collect();
        writeln!(
            proof,
            "def r{i} : Report := {report}
theorem closed{i} : check r{i}.gates r{i}.steps = true := by decide +kernel
example : check r{i}.gates [] = false := by decide +kernel
theorem projected{i} : r{i}.count = solved r{i}.gates r{i}.steps r{i}.row ∧
    (r{i}.many = true ↔ 2 ≤ r{i}.count) := by decide +kernel
theorem residual{i} : r{i}.many = true ↔ Possible r{i}.gates r{i}.row 2 := by
  rw [projected{i}.2,projected{i}.1]
  exact Fresh.ScriptSuffix.Multiplicity.exact _ _ closed{i} _ _ (by decide)
theorem checked{i} {{α : Type}} (x y : α) (accept : α → Prop) :
    Accepts (accept x) (accept y) r{i}.count ↔
      ∀ n, Possible r{i}.gates r{i}.row n → ∀ v ∈ replies x y n, accept v := by
  rw [projected{i}.1]
  exact Fresh.ScriptSuffix.Multiplicity.execute _ _ closed{i} _ _ _ _
theorem observed{i} : replies 1 7 {n} = {replies:?} ∧ min 2 {n} ≤ r{i}.count := by decide +kernel
#print axioms MultiplicityChecks.residual{i}
#print axioms MultiplicityChecks.checked{i}
#print axioms MultiplicityChecks.observed{i}"
        )
        .unwrap();
    }
    for (i, body) in [
        "work b = if b: channel::ask() else: channel::ask()",
        "work () = (channel::ask(), channel::ask())",
    ]
    .iter()
    .enumerate()
    {
        let open = prelude
            .compile_script(format!("{prefix}our {body}").into())
            .unwrap();
        let witness = open.schemes()[0].1.reply_witness().unwrap();
        writeln!(
            proof,
            "def display{i} : Display.Report := {witness}
example : display{i}.compact = true := by decide +kernel
theorem shown{i} (s : Display.Site) (mem : s ∈ display{i}.sites)
    {{α : Type}} (types : Nat → α → Prop) (x : α) :
    (∃ a ∈ s.names, ∃ j, (j,a) ∈ display{i}.labels ∧ types j x) ↔
    ∃ j ∈ s.ports, types j x :=
  display{i}.unionExact (by decide +kernel) s mem types x
#print axioms MultiplicityChecks.shown{i}"
        )
        .unwrap();
    }
    clients(prelude, proof);
    replay::check(prelude, prefix, proof);
    shots::check(prelude, prefix, proof);
    bodies::check(prelude, prefix, proof);
    guards::check(prelude, prefix, proof);
    proof.push_str("end MultiplicityChecks\n");
}

// Read the classes of answers (and, for a fold, its seed) from the
// open result, independently of the request counter on work.
fn published<const N: usize>(s: &Scheme) -> [bool; N] {
    let mut ty = &s.ty;
    let mut inputs = vec![];
    for _ in 0..N {
        let Ty::Arrow(input, row, next) = ty else {
            panic!("{s}")
        };
        let Ty::Input(i, None) = **input else {
            panic!("{s}")
        };
        assert!(row.result.is_empty());
        assert!(!inputs.contains(&i));
        inputs.push(i);
        ty = next;
    }
    let Ty::Arrow(_, row, result) = ty else {
        panic!("{s}")
    };
    assert!(row.result.is_empty());
    let Ty::Output(ids, Bound::NEVER) = result.as_ref() else {
        panic!("{s}")
    };
    assert!(ids.iter().all(|i| inputs.contains(i)));
    std::array::from_fn(|i| ids.contains(&inputs[i]))
}

fn clients(prelude: &Prelude, proof: &mut String) {
    let arms = [
        (" channel::ask()", "(.ask .done)"),
        (
            "\n    channel::ask()\n    channel::ask()",
            "(.ask fun _ => .ask .done)",
        ),
    ];
    for i in 0..4 {
        let (yes, a) = arms[i & 1];
        let (no, b) = arms[i >> 1];
        let src = format!(
            "act channel 'a:
    our ask: () -> 'a
my inner n (a:[channel _] _) = catch a: channel::ask(),k -> k n
my outer x (a:[channel _] _) = catch a: channel::ask(),k -> outer x (k x)
our work b=if b:{yes}
else:{no}
our run n x b=outer x (inner n (work b))"
        );
        let open = prelude.compile_script(src.as_str().into()).unwrap();
        let graph = open.schemes()[0].1.multiplicity_report.as_deref().unwrap();
        let [inner, outer] = published(&open.schemes()[1].1);
        let code = prelude
            .compile_script(format!("{src}\nrun 1 7 true\nrun 1 7 false").into())
            .unwrap();
        assert_eq!(published(&code.schemes()[1].1), [inner, outer]);
        let roots: Vec<u64> = code
            .run(&mut Vec::new(), 128)
            .unwrap()
            .iter()
            .map(|s| s.parse().unwrap())
            .collect();
        writeln!(
            proof,
            "def c{i} : Report := {graph}
theorem interface{i} {{α : Type}} (xs ys : List α) (live : xs ≠ []) (read : α → Prop) :
    (∀ x, Client.Published {inner} {outer} xs ys x → read x) ↔
    Client.Handles c{i}.gates c{i}.row xs ys read :=
  Client.published c{i}.gates c{i}.steps (by decide +kernel) c{i}.row {inner} {outer}
    (by decide +kernel) (by decide +kernel) xs ys live read
theorem roots{i} : Client.run [1] [7] {a} ++ Client.run [1] [7] {b} = {roots:?} ∧
    ∀ x ∈ ({roots:?} : List Nat), Client.Published {inner} {outer} [1] [7] x := by
  unfold Client.Published
  decide +kernel
#print axioms MultiplicityChecks.interface{i}
#print axioms MultiplicityChecks.roots{i}"
        )
        .unwrap();
    }
}
