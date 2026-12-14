//! One arm binds an integer and passes a lambda adding this integer
//! after a call to the old callback. Read the declaration and row graph
//! before any invocation, then read the flow and arithmetic image.
use super::*;
use crate::effect::nominal::syntax::script::Flow;
use crate::recursive::branch::{Step, handlers::Op};
use std::fmt::Write;

pub(super) fn check(prelude: &Prelude, proof: &mut String) {
    proof.push_str("namespace PayloadChecks\nopen Fresh.Effect FreshCallback CollectorCheck\n");
    for (i, (name, grant)) in [
        ("f", ""),
        ("z", ": () -> [feed] int"),
        ("f", ": () -> [_] int"),
    ]
    .into_iter()
    .enumerate()
    {
        let decl = format!(
            r#"act feed:
    our push: int -> int
    our more: () -> int
my one ()=1
our h({name}{grant},x:[feed] _)=catch x:
    feed::push n, k -> h((\_ -> {name} () + n),k ({name} ()))
    feed::more(), j -> h({name},j 7)"#
        );
        let open = prelude.compile_script(decl.as_str().into()).unwrap();
        let h = &open.schemes()[0].1;
        let report = h.callback_state.as_ref().unwrap_or_else(|| panic!("{h:?}"));
        let source = report
            .payload_source
            .as_ref()
            .unwrap_or_else(|| panic!("{report:?}"));
        let graph = &report.graph;
        let test = format!(
            "{decl}\nour run n=h(one,feed::push(n)*10000+feed::push(n+1)*100+feed::push(n+2))\nrun 4"
        );
        let script = prelude.compile_script(test.into()).unwrap();
        assert_eq!(script.schemes()[0].1.callback_state.as_ref(), Some(report));
        assert_eq!(script.run(&mut Vec::new(), 512).unwrap(), ["10510"]);
        let Flow::Control { steps, .. } = &script.flow else {
            panic!()
        };
        let fresh::Projection {
            sources,
            parent,
            start,
            arg,
            from,
            limit,
            invoke,
            dest,
            owner,
            make,
        } = fresh::project(steps, 1);
        let Step::Handler(op) = &steps[owner] else {
            panic!()
        };
        let Op::Enter(code) = op.as_ref() else {
            panic!()
        };
        let clause = &code.clauses[0];
        let payload = clause.payload.unwrap();
        assert!(clause.entry < make && make < invoke);
        let Step::Set {
            to: staged,
            from: input,
        } = steps[make - 1]
        else {
            panic!("no payload transfer")
        };
        assert_eq!(input, payload);
        let Step::Handler(op) = &steps[invoke] else {
            panic!()
        };
        let Op::Invoke(call) = op.as_ref() else {
            panic!()
        };
        let Step::Handler(op) = &steps[call.owner] else {
            panic!()
        };
        let Op::Enter(target) = op.as_ref() else {
            panic!()
        };
        let output = target.value.unwrap();
        let operand = steps[invoke + 1..target.after]
            .iter()
            .find_map(|s| match s {
                Step::Eval(i) => script.code.image().addition_operand(*i, dest),
                _ => None,
            })
            .expect("expected addition after the recursive Invoke");
        writeln!(
            proof,
            "def r{i} : CallbackState.Report := ⟨{source},{graph}⟩
theorem ok{i} : r{i}.check = true := by decide +kernel
def image{i} : Payload.Image :=
  ⟨⟨{sources:?},{parent},{start},{arg},{from},{limit}⟩,{payload},{staged},{operand},{dest},{output}⟩
theorem valid{i} : image{i}.check = true := by decide +kernel
example : ({{image{i} with staged := {parent}}}).check = false := by decide +kernel
example : ({{image{i} with operand := {arg}}}).check = false := by decide +kernel
theorem least{i} {{n : Nat}} (mem : Nat → Nat → Payload.Image.Memory)
    (cb arg out : Row n) (hit : arg (raw (key r{i}.source.trigger))) :
    Payload.Covers r{i}.source (image{i}.add mem) cb arg out ↔
    ∀ o, r{i}.forced cb arg r{i}.result o → out o :=
  (image{i}.exact valid{i} r{i} ok{i} mem cb arg out hit).1
theorem observed{i} (mem : Nat → Nat → Payload.Image.Memory) :
    let push := raw (n := 0) (key r{i}.source.trigger)
    Payload.run r{i}.source (image{i}.add mem) (.ret 1)
      (.ask push 4 fun a => .ask push 5 fun b => .ask push 6 fun c =>
        .ret (a*10000 + b*100 + c)) 4 = .ret (some 10510) := by
  rw [image{i}.add_eq valid{i} mem]
  rfl
#print axioms PayloadChecks.least{i}
#print axioms PayloadChecks.observed{i}
#print axioms PayloadChecks.valid{i}"
        )
        .unwrap();
    }
    proof.push_str("end PayloadChecks\n");
}
