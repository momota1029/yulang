//! Read the Make → Resume → Open → Invoke path from the compiled image.
//! Changing the names moves the closure to a different environment field.
use super::*;
use crate::effect::nominal::syntax::script::Flow;
use crate::recursive::branch::{
    Step,
    handlers::{Closing, Op, Source},
};
use std::fmt::Write;

fn op(step: &Step) -> Option<&Op> {
    match step {
        Step::Handler(code) => Some(code),
        _ => None,
    }
}

pub(super) fn check(prelude: &Prelude, proof: &mut String) {
    proof.push_str("namespace FreshChecks\nopen FreshCallback\n");
    for (i, name) in ["f", "z"].iter().enumerate() {
        let src = format!(
            r#"act ask:
    our get: () -> int
my one ()=1
our h({name},n:int,x:[ask] _)=catch x:
    ask::get(), k -> h((\_ -> {name} () + n),n+1,k ({name} ()))
our run n=h(one,n,ask::get()*10000+ask::get()*100+ask::get())
run 4"#
        );
        let script = prelude.compile_script(src.into()).unwrap();
        assert_eq!(script.run(&mut Vec::new(), 512).unwrap(), ["10510"]);
        let scheme = &script.schemes()[0].1;
        let [plan] = &*scheme.fresh_callbacks else {
            panic!("expected one recipe")
        };
        assert_eq!(plan.name, *name);
        assert_eq!(plan.captures.len(), 2);
        let Flow::Control { steps, .. } = &script.flow else {
            panic!("no image")
        };
        let Projection {
            sources,
            parent,
            start,
            arg,
            from,
            limit,
            ..
        } = project(steps, 2);
        writeln!(
            proof,
            "def layout{i} : Layout := ⟨{sources:?},{parent},{start},{arg},{from},{limit}⟩
theorem ok{i} : layout{i}.check = true := by decide +kernel
example : ({{layout{i} with recursiveArgument := {}}}).check = false := by decide +kernel
theorem enter{i} {{V : Type}} (old live : Fresh.ScriptHandler.Cells V) (blank : V) :
    Fresh.ScriptCall.invoke (fun j => decide ({from} ≤ j ∧ j < {limit})) blank
      (layout{i}.open old live) [({from},{arg})] {from} = old {parent} :=
  layout{i}.invoke ok{i} old live blank
#print axioms FreshChecks.enter{i}",
            start + 2
        )
        .unwrap();
    }
    proof.push_str("end FreshChecks\n");
}

pub(super) struct Projection {
    pub sources: Vec<usize>,
    pub parent: usize,
    pub start: usize,
    pub arg: usize,
    pub from: usize,
    pub limit: usize,
    pub invoke: usize,
    pub dest: usize,
    pub owner: usize,
    pub make: usize,
}

pub(super) fn project(steps: &[Step], state_len: usize) -> Projection {
    let (owner, code) = steps
        .iter()
        .enumerate()
        .find_map(|(pc, s)| match op(s)? {
            Op::Enter(c) if c.initial.len() == state_len => Some((pc, c)),
            _ => None,
        })
        .unwrap();
    let region = &steps[owner..code.after];
    let (tag, staged, make) = region
        .iter()
        .enumerate()
        .find_map(|(pc, s)| match op(s)? {
            Op::Closing(Closing::Make { tag, to }) => Some((*tag, *to, owner + pc)),
            _ => None,
        })
        .unwrap();
    let Some(Op::Closing(Closing::Recipe { layout })) = op(&steps[tag]) else {
        panic!()
    };
    let sources: Vec<_> = layout
        .iter()
        .map(|s| match s {
            Source::Cell(index) => *index,
            _ => panic!("unexpected resumption"),
        })
        .collect();
    let slot = region
        .iter()
        .find_map(|s| match op(s)? {
            Op::Resume {
                owner: id,
                wrap: true,
                args,
                ..
            } if *id == owner => args.iter().position(|r| *r == staged),
            _ => None,
        })
        .unwrap();
    let parent = code.body_end + slot;
    let (from, start) = region
        .iter()
        .find_map(|s| match op(s)? {
            Op::Closing(Closing::Open {
                tag: t,
                from,
                first,
                ..
            }) if *t == tag => Some((*from, *first)),
            _ => None,
        })
        .unwrap();
    assert!(
        region
            .iter()
            .any(|s| matches!(s,Step::Set{to,from:src} if *to == from && *src == parent))
    );
    let (arg, limit, invoke, dest) = region
        .iter()
        .enumerate()
        .find_map(|(pc, s)| {
            let Op::Invoke(call) = op(s)? else {
                return None;
            };
            let Op::Enter(c) = op(&steps[call.owner])? else {
                return None;
            };
            let &[(dest, arg)] = call.args.as_slice() else {
                return None;
            };
            (dest == from && c.first == dest).then_some((arg, c.body_end, owner + pc, call.dest))
        })
        .unwrap();
    Projection {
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
    }
}
