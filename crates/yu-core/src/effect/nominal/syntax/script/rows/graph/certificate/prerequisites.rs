//! §6.3. Re-run the kernel's declarative search and compare the paired
//! result with the closed projection published by the actual row graph.
use super::*;
use crate::effect::nominal::syntax::script::attached::{
    Row,
    evidence::{Answer, Inputs, ValueOf},
    table::{atom, ops, owner},
};
use std::fmt::Write;

mod ports;

impl Graph {
    pub(in super::super) fn record_prerequisite(
        &mut self,
        source: Id,
        role: u64,
        base: Base,
        answer: &Answer<Id>,
    ) {
        if answer.height == 0 || self.has_assumptions() || answer.rows.is_empty() {
            return;
        }
        let Some(receiver) = self.ground(source) else {
            return;
        };
        let Some(actual) = answer.value else {
            return;
        };
        let value = match actual {
            ValueOf::Sequence(..) => return,
            ValueOf::Fixed(b) => atom(b),
            ValueOf::Nominal(id) => owner(id, Vec::new()),
            ValueOf::Input(i) => {
                let Some(value) = self.ground(i) else {
                    return;
                };
                value
            }
        };
        for (k, row) in answer.rows.iter().enumerate() {
            let Row::Fixed(keys) = row else {
                continue;
            };
            self.prerequisite_reports.push(format!(
                "(⟨{role},[{receiver},{}]⟩,{k},{value},{})",
                atom(base),
                ops(keys)
            ));
        }
    }

    fn ground(&self, root: Id) -> Option<String> {
        let reads = super::super::prerequisites::Reads::default();
        let mut stack = vec![(root, false)];
        let mut items = Vec::new();
        let mut seen = HashSet::new();
        while let Some((id, done)) = stack.pop() {
            if let Some((head, _)) = self.variants.get(&id) {
                let layout = head.layout.as_ref()?;
                if done {
                    let args = items.split_off(items.len() - layout.arity);
                    items.push(owner(layout.id, args));
                } else {
                    if !seen.insert(id) {
                        return None;
                    }
                    stack.push((id, true));
                    for i in (0..layout.arity).rev() {
                        stack.push((self.parameter(id, i).ok()?, false));
                    }
                }
            } else {
                let env = super::super::prerequisites::Wave {
                    graph: self,
                    reads: &reads,
                };
                items.push(atom(env.atom(id).ok()?));
            }
        }
        items.pop()
    }
}

pub(super) fn check(prelude: &Prelude, proof: &mut String) {
    proof.push_str(
        "
namespace PrerequisiteChecks
open Fresh Fresh.Effect Fresh.Interval Fresh.Interval.Where Prerequisites
abbrev Table := List (Rule × List Entry × List RowEq.Equation × Option RowEq.Dispatch.Body)
abbrev Request := Goal × Nat × Named.Value × List Key
def registry (t : Table) : Registry :=
  ⟨List.range t.length,fun i => (t[i]?.map Prod.fst).getD ⟨⟨0,[]⟩,[],[],[]⟩⟩
def slots (t : Table) : Slots := fun i k => t[i]?.bind fun r => r.2.1[k]?
def conditions (t : Table) : RowEq.Constraints := fun i =>
  (t[i]?.map fun r => r.2.2.1).getD []
def bodies (t : Table) : RowEq.Dispatch.Bodies := fun i => t[i]?.bind fun r => r.2.2.2
def agrees (t : Table) (q : Request) : Bool :=
  decide (RowEq.query (registry t) (slots t) (conditions t) q.1 0 q.2.1 = some q.2.2)
def warranted (t : Table) (q : Request) : Prop :=
  (registry t).Valid ∧ ∃ e, (registry t).Derives q.1 e ∧
    RowEq.Coherent (slots t) (conditions t) e ∧
    e.answer 0 = some q.2.2.1 ∧ Reads (slots t) e q.2.1 q.2.2.2
theorem exact (t : Table) (qs : List Request) (ok : qs.all (agrees t) = true) :
    ∀ q ∈ qs, warranted t q := by
  intro q mem
  exact RowEq.query_exact.mp (of_decide_eq_true (List.all_eq_true.mp ok q mem))
",
    );
    let cases = [
        (
            r#"act ask:
    our get: () -> int
role Pick 'c 'k:
    type value
    type effects
    our c.pick: 'k -> [effects] value
struct inner {x:int} with:
    impl Pick int:
        type value=int
        type effects=[ask]
        our p.pick i=ask::get() + p.x + i
struct wrapper 'a {x:'a}
impl Pick (wrapper 'a) int where 'a: Pick(int,value='v,effects='e):
    type value='v
    type effects='e
    our p.pick i=p.x.pick i
our at c i=c.pick i
our wrap x=at (wrapper {x:x}) 1
our run n=wrap (wrapper {x:wrapper {x:inner {x:n}}})
catch run 7: ask::get(), k -> k 4 + k 5"#,
            "25",
            1,
        ),
        (
            r#"act a:
    our get: () -> int
act b:
    our get: () -> int
role Pick 'c 'k:
    type value
    type effects
    our c.pick: 'k -> [effects] value
struct left {v:int} with:
    impl Pick int:
        type value=int
        type effects=[a]
        our x.pick k=x.v + a::get()
struct right {v:int} with:
    impl Pick int:
        type value=int
        type effects=[b]
        our x.pick k=x.v + b::get()
struct duo 'a 'b {one:'a,two:'b}
impl Pick (duo 'p 'q) int where Pick('p,int,value=int,effects='e), 'q: Pick(int,value=int,effects='f):
    type value=int
    type effects='f
    our x.pick k=x.two.pick k
our read n=(duo {one:left {v:0},two:right {v:n}}).pick 1
catch read 7: b::get(), k -> k 9"#,
            "16",
            1,
        ),
        (
            r#"act ask:
    our get: () -> int
role Pick 'c 'k:
    type value
    type effects
    our c.pick: 'k -> [effects] value
struct inner {x:int} with:
    impl Pick int:
        type value=int
        type effects=[ask]
        our p.pick i=ask::get() + p.x + i
struct text {x:str} with:
    impl Pick int:
        type value=str
        type effects=[]
        our p.pick i=p.x
struct wrapper 'a {x:'a}
impl Pick (wrapper 'a) int where 'a: Pick(int,value='v,effects='e):
    type value='v
    type effects='e
    our p.pick i=p.x.pick i
our at c i=c.pick i
our wrap x=at (wrapper {x:x}) 1
our run n=wrap (wrapper {x:inner {x:n}})
our msg s=wrap (text {x:s})
(msg "ok", (catch run 7: ask::get(), k -> k 4 + k 5))"#,
            "(\"ok\", 25)",
            2,
        ),
    ];
    let shared = cases[1]
        .0
        .replace("value=int,effects=", "value='v,effects=")
        .replace(
            "type value=int\n    type effects='f",
            "type value='v\n    type effects='f",
        );
    let nested = r#"role Pick 'c 'k:
    type value
    type effects
    our c.pick: 'k -> [effects] value
struct box 'a {v:'a} with:
    impl Pick int:
        type value='a
        type effects=[]
        our x.pick k=x.v
struct tag 'a {value:'a}
struct duo 'a 'b {one:'a,two:'b}
impl Pick (duo 'p 'q) int where Pick('p,int,value='v,effects='e), 'q: Pick(int,value='v,effects='f):
    type value='v
    type effects='f
    our x.pick k=x.two.pick k
our read (n:int)=(duo {one:box {v:tag {value:0}},two:box {v:tag {value:n}}}).pick 1
(read 7).value"#;
    let same = shared
        .replace("effects=[a]", "effects=[b]")
        .replace("a::get()", "b::get()")
        .replace("='f", "='e")
        .replace(
            "our read n=(duo",
            "struct wrap 'a {inside:'a}
impl Pick (wrap 't) int where 't: Pick(int,value=int,effects='r):
    type value=int
    type effects='r
    our w.pick k=w.inside.pick k
our read n=(wrap {inside:duo",
        )
        .replace("two:right {v:n}}).pick", "two:right {v:n}}}).pick")
        .replace("k 9", "k 4 + k 5");
    let fixed = shared.replace("effects='e", "effects='[a]");
    let flipped = same
        .replace(
            "Pick('p,int,value='v,effects='e), 'q: Pick(int,value='v,effects='e)",
            "'q: Pick(int,value='v,effects='e), Pick('p,int,value='v,effects='e)",
        )
        .replace("x.two.pick k", "x.one.pick k");
    let keyed = r#"act ask:
    our get: () -> int
role Pick 'c 'k:
    type value
    type effects
    our c.pick: 'k -> [effects] value
struct cell {v:int} with:
    impl Pick int:
        type value=int
        type effects=[ask]
        our x.pick i=x.v + ask::get() + i
struct keyed 'c 'k {key:'k,inner:'c}
impl Pick (keyed 'p 'q) int where 'p: Pick('q,value='v,effects='e):
    type value='v
    type effects='e
    our x.pick i=x.inner.pick x.key
our read n=(keyed {key:3,inner:keyed {key:5,inner:cell {v:n}}}).pick 1
catch read 7: ask::get(), k -> k 4 + k 5"#;
    let all = cases.into_iter().chain([
        (shared.as_str(), "16", 1),
        (nested, "7", 1),
        (&same, "23", 1),
        (&fixed, "16", 1),
        (&flipped, "9", 1),
        (keyed, "33", 1),
    ]);
    let mut ports = String::new();
    for (i, (source, expected, n)) in all.enumerate() {
        let script = prelude.compile_script(source.into()).unwrap();
        let roots = script.run(&mut Vec::new(), 64).unwrap();
        assert_eq!(roots, [expected]);
        let report = script.prerequisites.as_ref().unwrap();
        if i == 8 {
            composed(prelude, keyed, &script, proof);
            ports::check(prelude, keyed, report, &mut ports);
        }
        if matches!(i, 5 | 7 | 8) {
            let [call] = report.calls.as_slice() else {
                panic!(
                    "case {i} needs one closed dictionary call, found {}",
                    report.calls.len()
                );
            };
            writeln!(proof,"def called{i} : Goal := {}\ndef recv{i} : RowEq.Dispatch.Receiver := {}\ndef arg{i} : Int := {}",call.goal,call.receiver,call.argument).unwrap();
            let scheme = &script
                .schemes()
                .iter()
                .find(|(name, _)| name == "read")
                .unwrap()
                .1;
            let instance = scheme.activate(&[], &[Default::default()]).unwrap();
            let ops = &instance.steps[0];
            assert_eq!(ops.len(), 1);
            let mark = ops.iter().next().unwrap();
            let answer = roots[0].parse::<i64>().unwrap();
            writeln!(
                proof,
                "def get{i} : Key := ⟨{},{}⟩\ndef vm{i} : Int := {answer}",
                mark.parent, mark.op
            )
            .unwrap();
        }
        let report = script.prerequisites.unwrap();
        let table = report.table;
        let mut reports = report.queries;
        reports.sort();
        reports.dedup();
        assert_eq!(reports.len(), n);
        let queries = reports.join(",");
        writeln!(
            proof,
            "
def t{i} : Table := {table}
def qs{i} : List Request := [{queries}]
theorem grounded{i} : ∀ q ∈ qs{i}, warranted t{i} q :=
  exact t{i} qs{i} (by decide +kernel)
theorem missing{i} : (qs{i}.all (agrees (t{i}.filter fun e => !e.1.needs.isEmpty))) = false :=
  by decide +kernel
#print axioms grounded{i}
#print axioms missing{i}"
        )
        .unwrap();
    }
    proof.push_str(
        r#"
-- Modify the second child's value only. The first supplies the result
-- type, the second supplies the row. Erasing the equation would make
-- this invalid pair indistinguishable from the original request.
def changed : Table := t3.modify 1 fun (r,rows) =>
  ({ r with outputs := [(0,.atom .str)] },rows)
theorem disagreement : qs3.all (fun q =>
    (query (registry changed) (slots changed) q.1 0 q.2.1).isNone) = true :=
  by decide +kernel
theorem unchecked : qs3.all (agrees (changed.map fun (r,rows) =>
    ({ r with equations := [] },rows))) = true :=
  by decide +kernel
#print axioms disagreement
#print axioms unchecked
-- The inner dictionary shares a variable between two rows. Changing
-- only the unprojected row breaks this equality.
def removeSlot (t : Table) (i : Nat) : Table :=
  t.modify i fun (r,_,eqs) => (r,[.fixed []],eqs)
def rulesMatter (t : Table) (q : Request) : Bool :=
  (RowEq.query (registry t) (slots t) (conditions t) q.1 0 q.2.1).isNone &&
  decide (query (registry t) (slots t) q.1 0 q.2.1 = some q.2.2)
theorem nestedRows : qs5.all (rulesMatter (removeSlot t5 1)) = true :=
  by decide +kernel
-- This witness format checks equality to the cap. A pure child fails
-- that stronger check but is legal under the covariant source bound.
theorem emptyFailsEqualityOnly : qs6.all (rulesMatter (removeSlot t6 0)) = true :=
  by decide +kernel
-- Copy [b] into the unused first premise and verify that it actually
-- exceeds [a], independently of the equality check.
def wrongRow : Table :=
  t6.modify 0 fun (r,_,rest) => (r,(t6[1]'(by decide)).2.1,rest)
theorem exceedsBound : (match slots wrongRow 0 0, conditions wrongRow 2 with
    | some (.fixed xs), [(.child 0 0, .fixed ys)] => xs.any (fun k => decide (k ∉ ys))
    | _, _ => false) = true := by decide +kernel
theorem unusedRow : qs6.all (rulesMatter wrongRow) = true :=
  by decide +kernel
#print axioms nestedRows
#print axioms emptyFailsEqualityOnly
#print axioms exceedsBound
#print axioms unusedRow
-- The inner node projects its first premise and calls its second.
-- The field selected by that premise differs between the two programs.
open RowEq.Dispatch
-- Program 8 replaces the key twice using the first field of each record.
"#,
    );
    for i in [5, 7, 8] {
        writeln!(
            proof,
            "
def requested{i} := (qs{i}[0]'(by decide)).1
theorem agreed{i} : requested{i} = called{i} := by decide +kernel
theorem replayed{i} : observe (registry t{i}) (slots t{i}) (conditions t{i}) (bodies t{i})
    requested{i} recv{i} arg{i} 1 get{i} 4 5 = some ([get{i}],vm{i}) := by decide +kernel
theorem dispatch{i} : ∃ t, Warranted (registry t{i}) (slots t{i}) (conditions t{i}) (bodies t{i})
    requested{i} recv{i} [get{i}] t ∧
    RecursiveMember.replay get{i} 4 5 (run t arg{i} 1 (n := 0)) = .ret (some vm{i}) ∧
    ∀ (w limit x y : Nat) (i : Int) (label : Key),
      (RecursiveMember.replay label x y (run t i limit (n := w))).Fits
        (MethodBody.offers [get{i}]) (fun _ => True) :=
  (observed replayed{i}).2
#print axioms agreed{i}
#print axioms replayed{i}
#print axioms dispatch{i}
"
        )
        .unwrap();
    }
    proof.push_str(&ports);
    proof.push_str(include_str!("prerequisites/consumers.lean.in"));
    proof.push_str("\nend PrerequisiteChecks\n");
}

// Use the same method, goal and closed receiver in all four consumers.
// The VM reports below and the instantiated public rows are independent.
fn composed(
    prelude: &Prelude,
    src: &str,
    direct: &crate::effect::nominal::syntax::script::Script,
    proof: &mut String,
) {
    let (defs, _) = src.split_once("catch read").unwrap();
    let program = [
        defs,
        r#"my compose f g x = f (g x)
my exposed f (g: _ -> [ask] _) x = f (g x)
my drop (a:[ask] _) = 41
my stop (a:[ask] _) = catch a: ask::get(), k -> 43
my send (a:[ask] _) = ask::get()
our ignored x = compose drop read x
our protected x = compose stop read x
our caught x = exposed stop read x
our produced x = compose send read x
ignored 7
(catch protected 7: ask::get(), k -> k 4 + k 5)
caught 7
(catch produced 7: ask::get(), k -> k 4 + k 5)"#,
    ]
    .concat();
    let script = prelude.compile_script(program.into()).unwrap();
    let original = direct.prerequisites.as_ref().unwrap();
    let report = script.prerequisites.as_ref().unwrap();
    assert_eq!(original.table, report.table);
    assert_eq!(
        original.queries.iter().collect::<HashSet<_>>(),
        report.queries.iter().collect::<HashSet<_>>()
    );
    assert!(!report.calls.is_empty());
    let call = &original.calls[0];
    for c in &report.calls {
        assert_eq!(
            (&c.goal, &c.receiver, &c.argument),
            (&call.goal, &call.receiver, &call.argument)
        );
    }
    let mut rows = Vec::new();
    for name in ["read", "ignored", "protected", "caught", "produced"] {
        let (_, scheme) = script.schemes().iter().find(|(n, _)| n == name).unwrap();
        let step = scheme.activate(&[], &[Default::default()]).unwrap();
        let [row] = step.steps.as_slice() else {
            panic!("one result arrow")
        };
        let mut entries = Vec::new();
        for op in row.iter() {
            assert!(op.weight.iter().all(|x| *x == 0));
            entries.push(format!("⟨{},{}⟩", op.parent, op.op));
        }
        rows.push(format!("[{}]", entries.join(",")));
    }
    let outputs = script
        .run(&mut Vec::new(), 64)
        .unwrap()
        .iter()
        .map(|s| s.parse::<i64>().unwrap())
        .collect::<Vec<_>>();
    assert_eq!(outputs, [41, 33, 43, 9]);
    writeln!(
        proof,
        "def published : List (List Key) := [{}]\ndef answers : List Int := {outputs:?}",
        rows.join(",")
    )
    .unwrap();
}
