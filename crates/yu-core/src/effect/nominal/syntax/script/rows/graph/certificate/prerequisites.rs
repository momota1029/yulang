//! §6.3. Re-run the kernel's declarative search and compare the paired
//! result with the closed projection published by the actual row graph.
use super::*;
use crate::effect::nominal::syntax::script::attached::{
    Row,
    evidence::{Answer, Inputs, ValueOf},
    table::{atom, ops, owner},
};
use std::fmt::Write;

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
        let value = match answer.value {
            ValueOf::Fixed(b) => atom(b),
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
                items.push(atom(self.atom(id).ok()?));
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
abbrev Table := List (Rule × List Entry)
abbrev Request := Goal × Nat × Named.Value × List Key
def registry (t : Table) : Registry :=
  ⟨List.range t.length,fun i => (t[i]?.map Prod.fst).getD ⟨⟨0,[]⟩,[],[],[]⟩⟩
def slots (t : Table) : Slots := fun i k => t[i]?.bind fun r => r.2[k]?
def agrees (t : Table) (q : Request) : Bool :=
  decide (query (registry t) (slots t) q.1 0 q.2.1 = some q.2.2)
def warranted (t : Table) (q : Request) : Prop :=
  (registry t).Valid ∧ ∃ e, (registry t).Derives q.1 e ∧
    e.answer 0 = some q.2.2.1 ∧ Reads (slots t) e q.2.1 q.2.2.2
theorem exact (t : Table) (qs : List Request) (ok : qs.all (agrees t) = true) :
    ∀ q ∈ qs, warranted t q := by
  intro q mem
  exact query_exact.mp (of_decide_eq_true (List.all_eq_true.mp ok q mem))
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
    let all = cases
        .into_iter()
        .chain([(shared.as_str(), "16", 1), (nested, "7", 1)]);
    for (i, (source, expected, n)) in all.enumerate() {
        let script = prelude.compile_script(source.into()).unwrap();
        assert_eq!(script.run(&mut Vec::new(), 64).unwrap(), [expected]);
        let (table, mut reports) = script.prerequisites.unwrap();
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
end PrerequisiteChecks
"#,
    );
}
