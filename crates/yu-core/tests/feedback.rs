use yu_core::interval::{Base, Term::Atom};
use yu_core::method::block::{Head, Member};
use yu_core::method::feedback::{Site, Watch, resolve};
use yu_core::method::{Scope, Selection::*, Target};
use yu_core::mono::{Entry, Value};
use yu_core::recursive::{
    Action, Arg, Body, Definition, Definitions, Error, Parameter, effects::Failure,
};

fn methods() -> Scope {
    Scope {
        effect_methods: [((7, 4), 2), ((8, 4), 3), ((8, 5), 4)].into(),
        ..Scope::default()
    }
}

fn member(name: u64, heads: Vec<Head>, calls: Vec<u64>) -> Member {
    Member {
        name,
        heads,
        calls,
        annotation: None,
    }
}

fn watch(scope: &Scope, caller: u64, producer: u64, name: u64) -> Watch<'_> {
    Watch {
        caller,
        producer,
        site: Site {
            scope,
            name,
            receiver: None,
        },
    }
}

#[test]
fn late_parent_unlocks_a_second_site_without_changing_the_first() {
    let scope = methods();
    let mut ms = [
        member(0, vec![], vec![1]),
        member(1, vec![Head::Known(7)], vec![0]),
        member(2, vec![Head::Known(8)], vec![0]),
        member(4, vec![Head::Tail(8)], vec![]),
    ];
    let mut ws = [watch(&scope, 0, 1, 4), watch(&scope, 0, 1, 5)];
    let a = resolve(&ms, &ws);
    assert_eq!(a.rounds, 2);
    assert_eq!(
        a.answers,
        [Unique(Target::Effect(7, 2)), Unique(Target::Effect(8, 4))]
    );
    assert_eq!(a.rows.resolve(1, &scope, 4, None), Ambiguous);
    assert!(a.rows.heads(1).any(|x| x == Head::Tail(8)));
    ms[0].annotation = Some([7].into());
    ms.reverse();
    ws.reverse();
    let b = resolve(&ms, &ws);
    assert!(!b.annotations_valid);
    assert_eq!(a.rounds, b.rounds);
    assert!(a.answers.iter().eq(b.answers.iter().rev()));
}

#[test]
fn same_wave_cannot_affect_a_neighbor_or_bootstrap_itself() {
    let scope = methods();
    let mut ms = [
        member(1, vec![Head::Known(7)], vec![]),
        member(2, vec![Head::Known(8), Head::Known(7)], vec![]),
    ];
    let mut ws = [watch(&scope, 1, 1, 4), watch(&scope, 8, 1, 4)];
    for _ in 0..2 {
        let a = resolve(&ms, &ws);
        assert_eq!(a.answers, [Unique(Target::Effect(7, 2)); 2]);
        assert_eq!(a.rounds, 1);
        ws.reverse();
    }
    ms[0].heads = vec![Head::Tail(7)];
    let a = resolve(&ms, &ws);
    assert_eq!(a.rounds, 0);
    assert_eq!(a.answers, [Unique(Target::RequireField); 2]);
    assert_eq!(a.rows.heads(8).count(), 0);
}

#[test]
fn propagation_completes_before_lookup_and_does_not_forward_the_producer() {
    let scope = methods();
    let mut ms = [
        member(1, vec![Head::Known(7)], vec![5]),
        member(5, vec![Head::Known(8)], vec![]),
    ];
    let ws = [watch(&scope, 0, 1, 4)];
    assert_eq!(resolve(&ms, &ws).answers, [Ambiguous]);
    ms[1].heads.clear();
    let a = resolve(&ms, &ws);
    assert_eq!(a.answers, [Unique(Target::Effect(7, 2))]);
    assert_eq!(a.rows.heads(0).count(), 0);
}

#[test]
fn prior_tiers_and_late_replay_are_independent() {
    let mut scope = methods();
    scope.roles.push(1);
    scope.role_methods.insert((1, 6), 77);
    let mut direct = watch(&scope, 1, 0, 4);
    direct.site.receiver = Some(&[yu_core::method::Direct::Field]);
    let rows = [
        member(0, vec![Head::Known(7)], vec![]),
        member(2, vec![Head::Known(8)], vec![]),
        member(4, vec![Head::Known(9)], vec![]),
    ];
    let ws = [
        direct,
        watch(&scope, 1, 0, 6),
        watch(&scope, 5, 0, 4),
        watch(&scope, 2, 5, 5),
    ];
    let r = resolve(&rows, &ws);
    assert_eq!(r.rounds, 2);
    assert_eq!(
        r.answers[0],
        Unique(Target::Direct(yu_core::method::Direct::Field))
    );
    assert_eq!(r.answers[1], Unique(Target::Role(1, 77)));
    assert_eq!(r.rows.heads(1).count(), 0);
    assert!(r.rows.heads(5).any(|x| x == Head::Known(9)));
}

#[test]
fn deep_chain_advances_on_new_facts_only() {
    let n = 5000;
    let mut scope = Scope::default();
    scope.effect_methods.insert((7, 4), n + 1);
    let ms = [
        member(0, vec![Head::Known(7)], vec![]),
        member(n + 1, vec![Head::Known(7)], vec![]),
    ];
    let ws: Vec<_> = (0..n).rev().map(|i| watch(&scope, i + 1, i, 4)).collect();
    let a = resolve(&ms, &ws);
    assert_eq!(a.rounds, n as usize);
    assert!(
        a.answers
            .iter()
            .all(|x| *x == Unique(Target::Effect(7, n + 1)))
    );
}

#[test]
fn a_method_with_no_row_facts_still_merges_the_scc_and_checks_its_argument() {
    let scope = methods();
    let def = |base, action| Definition {
        param: Parameter::Plain(Atom(base)),
        body: Body::One(action),
        extra: vec![],
    };
    let mut group = Definitions {
        names: vec![0, 1, 2],
        declarations: [
            (
                0,
                def(Base::Int, Action::Dot(1, "run".into(), 9, Arg::Input)),
            ),
            (1, def(Base::Int, Action::Ret(Arg::Input))),
            (
                2,
                def(
                    Base::Int,
                    Action::Call(0, Arg::Literal(Value::Num(1.into()))),
                ),
            ),
        ]
        .into(),
        captured: vec![],
    };
    let rows = [member(1, vec![Head::Known(7)], vec![])];
    let lookup = |_: u64, _: &yu_core::mono::assemble::Dot| Site {
        scope: &scope,
        name: 4,
        receiver: None,
    };
    let a = group.infer_effects(&rows, lookup).unwrap();
    assert_eq!(a.stats().saved_components, 2);
    assert!(a.solve(&[Entry::IntInt(0)]).is_some());
    assert!(a.solve(&[Entry::BoolInt(0)]).is_none());
    group.declarations.get_mut(&2).unwrap().param = Parameter::Plain(Atom(Base::Bool));
    assert!(matches!(
        group.infer_effects(&rows, lookup),
        Err(Failure::Value(Error::InconsistentComponent(_)))
    ));
    assert!(matches!(
        group.infer_effects(&[], lookup),
        Err(Failure::OtherTier {
            answer: Unique(Target::RequireField),
            ..
        })
    ));
}
