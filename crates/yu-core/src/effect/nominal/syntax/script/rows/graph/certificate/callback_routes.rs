//! Recover a one-parent projection from the final VM code. The
//! visibility bit comes from Perform, independently of the transfer.
//! There is one direct call of each parameter in a separate reply.
use super::*;
use crate::effect::{infer::Row, nominal::syntax::script::Flow};
use crate::recursive::branch::{
    Step,
    handlers::{Closing, Op, Source},
};
use std::{collections::BTreeMap, fmt::Write};

fn op(step: &Step) -> Option<&Op> {
    match step {
        Step::Handler(code) => Some(code),
        _ => None,
    }
}

fn bit(allowed: bool) -> &'static str {
    if allowed { ".glob" } else { ".hidden" }
}

pub(super) fn check(prelude: &Prelude, proof: &mut String) {
    proof.push_str("namespace MixedCallbacks\nopen Fresh.Effect CallbackState.Routing\n");
    for (i, (params, expected)) in [
        ("f: () -> [ask] int,g", 84443),
        ("f,g: () -> [ask] int", 434443),
        ("f: () -> [ask] int,g: () -> [_] int", 80908),
    ]
    .into_iter()
    .enumerate()
    {
        let src = format!(
            "act ask:
    our get: () -> int
    our second: () -> int
    our more: () -> int
our left ()=ask::more()+1
my right ()=ask::more()+2
our h({params},x:[ask] _)=catch x:
    ask::get(), k -> h(g,f,k (f ()))
    ask::second(), m -> h(g,f,m (g ()))
    ask::more(), j -> h(f,g,j 7)
our run ()=h(left,right,ask::get()*10000+ask::get()*100+ask::get())
my outer (x:[ask] _)=catch x: ask::more(),j -> outer (j 42)
outer (run ())"
        );
        let script = prelude.compile_script(src.into()).unwrap();
        assert_eq!(
            script.run(&mut Vec::new(), 128).unwrap(),
            [expected.to_string()]
        );
        let schemes = script.schemes();
        let raw = schemes[0]
            .1
            .activate(&[], &[Row::new()])
            .unwrap()
            .steps
            .remove(0);
        assert_eq!(raw.len(), 1);
        let more = raw.iter().next().unwrap();
        let parent = more.parent;
        let mut ty = &schemes[1].1.ty;
        let mut grants = Vec::new();
        let mut escapes = Vec::new();
        for slot in 0..2 {
            let Ty::Arrow(cb, _, rest) = ty else {
                panic!("missing callback")
            };
            let Ty::Arrow(_, latent, _) = cb.as_ref() else {
                panic!("missing latent")
            };
            let [Atom::Import(_, grant, _)] = latent.result.as_slice() else {
                panic!("missing grant")
            };
            grants.push(grant.permission.allows(parent));
            ty = rest;
            let mut args = [Row::new(), Row::new()];
            args[slot] = raw.clone();
            let result = schemes[1]
                .1
                .activate(&args, &[Row::new(), Row::new(), Row::new()])
                .unwrap();
            escapes.push(!result.steps[2].is_empty());
        }

        let Flow::Control { steps, .. } = &script.flow else {
            panic!("no image")
        };
        let (owner, code) = steps
            .iter()
            .enumerate()
            .find_map(|(pc, s)| match op(s)? {
                Op::Enter(c) if c.initial.len() == 2 => Some((pc, c)),
                _ => None,
            })
            .unwrap();
        let mut packs = BTreeMap::new();
        let mut initial = BTreeMap::new();
        for (tag, s) in steps[..owner].iter().enumerate() {
            if let Some(Op::Closing(Closing::Pack { layout, to })) = op(s)
                && let [Source::Cell(origin)] = layout[..]
            {
                packs.insert(*to, (tag, origin));
            }
            if let Step::Set { to, from } = s {
                initial.insert(*to, *from);
            }
        }
        let mut entries = BTreeMap::new();
        let mut ports = BTreeMap::new();
        let mut edges = BTreeMap::new();
        let mut selected = BTreeMap::new();
        let mut current = None;
        for s in &steps[owner..code.after] {
            match op(s) {
                Some(Op::Closing(Closing::Select { from, cases, to })) => {
                    let src = from - code.body_end;
                    let keys: Vec<_> = cases.iter().map(|&(tag, _)| tag).collect();
                    assert!(src < 2 && keys.windows(2).all(|w| w[0] < w[1]));
                    if let Some(old) = ports.insert(src, keys.clone()) {
                        assert_eq!(old, keys);
                    }
                    let choices: Vec<_> = cases
                        .iter()
                        .map(|&(tag, source)| (tag, packs[&source].0))
                        .collect();
                    selected.insert(*to, (src, choices));
                }
                Some(Op::Closing(Closing::Open { from, tag, .. }))
                    if (code.body_end..code.body_end + 2).contains(from) =>
                {
                    assert!(current.replace((*from - code.body_end, *tag)).is_none());
                }
                Some(Op::Perform(send)) if current.is_some() => {
                    let (slot, tag) = current.take().unwrap();
                    assert!(ports[&slot].contains(&tag));
                    let origin = packs.values().find(|p| p.0 == tag).unwrap().1;
                    let entry = (origin, !send.hidden.contains(&owner));
                    if let Some(old) = entries.insert(tag, entry) {
                        assert_eq!(old, entry);
                    }
                }
                Some(Op::Resume {
                    owner: id, args, ..
                }) if *id == owner => {
                    for (dest, reg) in args.iter().enumerate() {
                        if let Some((src, choices)) = selected.get(reg) {
                            assert_eq!(*src, 1 - dest);
                            if let Some(old) = edges.insert((*src, dest), choices.clone()) {
                                assert_eq!(old, *choices);
                            }
                        }
                    }
                }
                _ => (),
            }
        }
        assert_eq!(edges.len(), 2);
        for (dest, root) in code.initial.iter().enumerate() {
            let (tag, origin) = packs[&initial[&root.unwrap()]];
            assert_eq!(entries[&tag], (origin, grants[dest]));
            assert!(ports[&dest].contains(&tag));
            assert_eq!(
                escapes[dest],
                entries.values().any(|&(o, seen)| o == origin && !seen)
            );
        }
        let ps: Vec<_> = ports.into_iter().collect();
        let vs = entries
            .iter()
            .map(|(tag, (origin, seen))| format!("⟨{tag},{origin},{}⟩", bit(*seen)))
            .collect::<Vec<_>>()
            .join(",");
        let es = edges
            .iter()
            .map(|(&(src, dest), choices)| {
                format!("⟨{src},{dest},{},{choices:?}⟩", bit(grants[dest]))
            })
            .collect::<Vec<_>>()
            .join(",");
        writeln!(
            proof,
            "def r{i} : Table := ⟨{ps:?},[{vs}],[{es}]⟩
theorem ok{i} : r{i}.check = true := by decide +kernel
example : ({{r{i} with entries := []}}).check = false := by decide +kernel
#print axioms MixedCallbacks.ok{i}"
        )
        .unwrap();
        if let Some(denied) = grants.iter().position(|&allowed| !allowed) {
            // Keep all tags, captures and edges intact. Giving a
            // visible seed its grant back after the swap must fail.
            let visible = 1 - denied;
            let root = code.initial[visible].unwrap();
            let (_, origin) = packs[&initial[&root]];
            writeln!(
                proof,
                "example : ({{r{i} with entries := r{i}.entries.map fun (v : Entry) =>
    if v.origin == {origin} then {{v with mask := .glob}} else v}}).check = false :=
  by decide +kernel"
            )
            .unwrap();
        }
        for (slot, root) in code.initial.iter().enumerate() {
            let (tag, origin) = packs[&initial[&root.unwrap()]];
            let mask = bit(grants[slot]);
            let flag = escapes[slot];
            let op = more.op;
            writeln!(
                proof,
                "theorem row{i}_{slot} {{n : Nat}} (x : Mark n) :
    r{i}.Emits {slot} {tag} x ⟨{parent},{op}⟩ ↔ x ≠ raw ⟨{parent},{op}⟩ ∨ {flag} = true := by
  have residual : r{i}.escapes {slot} ⟨{tag},{origin},{mask}⟩ ⟨{parent},{op}⟩ = {flag} := by decide +kernel
  rw [r{i}.exact ok{i} {slot} {tag} ⟨{tag},{origin},{mask}⟩ (by decide +kernel) rfl, residual]
#print axioms MixedCallbacks.row{i}_{slot}"
            )
            .unwrap();
        }
    }
    proof.push_str("end MixedCallbacks\n");
}
