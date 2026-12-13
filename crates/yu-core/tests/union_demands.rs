use yu_core::{
    fatal::Exit,
    interval::Base,
    method::demand::{Bounds, Demand},
    recursive::branch::{
        Error, Expr, Function, Op, Outcome, Program, Union, Value,
        cases::Layout,
        demands::{
            Scope,
            Slot::{self, Local, Result as Output, Variable},
        },
    },
};

fn lit(n: i32) -> Expr {
    Expr::Literal(Value::Num(n.into()))
}

fn functions(cycle: bool) -> Vec<Function> {
    let bit = || Expr::Literal(Value::Bit(true));
    vec![
        Function {
            bindings: vec![bit()],
            body: Expr::Branch(
                Expr::Read(1).into(),
                Expr::Read(0).into(),
                Expr::Call(1, Expr::Read(0).into()).into(),
            ),
        },
        Function {
            bindings: vec![lit(1)],
            body: Expr::Branch(
                bit().into(),
                Expr::Binary(Op::Add, Expr::Read(1).into(), lit(0).into()).into(),
                if cycle {
                    Expr::Call(0, Expr::Read(0).into())
                } else {
                    lit(0)
                }
                .into(),
            ),
        },
    ]
}

fn term(role: u64, input: Slot, shared: u64, name: u64, result: Slot) -> Demand<Slot> {
    let mut bounds = Bounds::at(input);
    bounds.upper.push(Variable(shared));
    Demand {
        role,
        inputs: vec![bounds],
        outputs: vec![(name, Bounds::at(result))],
    }
}

fn pair(upper: u64, name: u64) -> Scope {
    Scope {
        sites: vec![
            vec![term(5, Variable(11), 13, 0, Local(0, 0))],
            vec![term(5, Variable(12), upper, name, Local(1, 0))],
        ],
        ..Scope::default()
    }
}

#[test]
fn associated_result_constrains_the_whole_component_only() {
    for (cycle, upper, name, expected) in [
        (true, 13, 0, Union::atom(Base::Int)),
        (false, 13, 0, Union::ALL),
        (true, 14, 0, Union::ALL),
        (true, 13, 1, Union::ALL),
    ] {
        let p = Program::compile_with_demands(functions(cycle), pair(upper, name)).unwrap();
        assert_eq!(p.signature(0).unwrap().upper, expected);
        let vm = p.into_image().link().unwrap();
        let arg = Value::Num(42.into());
        assert_eq!(
            vm.run(0, arg.clone(), 6),
            Some(Exit::Return(Outcome::Value(arg)))
        );
        assert_eq!(
            vm.run(0, Value::Bit(true), 6).is_some(),
            expected.contains(Base::Bool)
        );
    }
}

#[test]
fn transitive_prerequisite_shares_input_but_owns_its_outputs() {
    let mut scope = Scope {
        sites: vec![
            vec![term(5, Local(0, 0), 11, 0, Local(1, 0))],
            vec![term(6, Local(1, 0), 11, 0, Local(1, 0))],
        ],
        ..Scope::default()
    };
    scope.needs.require(5, 7);
    scope.needs.require(7, 6);
    let p = Program::compile_with_demands(functions(true), scope).unwrap();
    assert_eq!(p.signature(0).unwrap().upper, Union::atom(Base::Int));
}

#[test]
fn conflicting_outputs_reject_even_when_the_group_is_unused() {
    let mut scope = pair(13, 0);
    for sites in &mut scope.sites {
        sites[0].inputs.clear();
        sites[0].outputs[0].1.center = Local(1, 0);
    }
    let why = Program::compile_with_demands(functions(true), scope).unwrap_err();
    assert_eq!(why.error, Error::Inconsistent);
}

#[test]
fn associated_type_of_tagged_result_flows_into_another_interval() {
    let layout = Layout {
        owner: 0,
        name: "choice".into(),
        parameters: vec!["a".into(), "b".into()],
        variants: vec![("left".into(), 1), ("right".into(), 2)],
    };
    let f = Function {
        bindings: vec![],
        body: Expr::Make(layout.into(), 0, Some(Expr::Read(0).into())),
    };
    let scope = Scope {
        sites: vec![vec![
            term(5, Variable(11), 13, 0, Output(1)),
            term(5, Variable(12), 13, 0, Output(2)),
        ]],
        ..Scope::default()
    };
    let p = Program::compile_with_demands(vec![f], scope).unwrap();
    let cols = p.projections(0).unwrap();
    assert!(cols[1].forwards && cols[2].forwards);
    let vm = p.into_image().link().unwrap();
    let payload = Value::Text("a".into());
    assert!(matches!(vm.run(0,payload.clone(),9),
        Some(Exit::Return(Outcome::Tagged {payload:Some(v),..})) if v == payload));
}

#[test]
fn invalid_addresses_never_alias_neighboring_columns_or_functions() {
    for (bad, error) in [
        (Local(3, 0), Error::Unbound(3)),
        (Local(0, 1), Error::Inconsistent),
        (Output(usize::MAX), Error::Inconsistent),
    ] {
        let mut scope = pair(13, 0);
        scope.sites[0][0].inputs[0].lower_terms.push(bad);
        let why = Program::compile_with_demands(functions(true), scope).unwrap_err();
        assert_eq!((why.function, why.error), (0, error));
    }
}
