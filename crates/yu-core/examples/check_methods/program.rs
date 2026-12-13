//! Fresh.Effect.Dot.Export.ProgramCases. Compare every argument type,
//! including missing entries, then load the emitted image and call it.
use serde::Deserialize;
use yu_core::{
    fatal::Exit,
    interval::Base,
    method::demand::Demand,
    recursive::branch::{
        Expr, Function, Op, Outcome, Program, Value,
        demands::{Scope, Slot},
    },
};

#[derive(Deserialize)]
pub(super) struct Sample {
    cycle: bool,
    edges: Vec<(u64, u64)>,
    items: Vec<Demand>,
    entries: Option<Vec<Option<[bool; 5]>>>,
}

fn functions(cycle: bool) -> Vec<Function> {
    let bit = || Expr::Literal(Value::Bit(true));
    let num = |n: i32| Expr::Literal(Value::Num(n.into()));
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
            bindings: vec![num(1)],
            body: Expr::Branch(
                bit().into(),
                Expr::Binary(Op::Add, Expr::Read(1).into(), num(0).into()).into(),
                if cycle {
                    Expr::Call(0, Expr::Read(0).into())
                } else {
                    num(0)
                }
                .into(),
            ),
        },
    ]
}

impl Sample {
    pub(super) fn check(self) -> bool {
        let mut scope = Scope::default();
        for (r, s) in self.edges {
            scope.needs.require(r, s);
        }
        scope.sites.resize_with(2, Vec::new);
        for (p, item) in self.items.into_iter().enumerate() {
            let i = p % 2;
            let bound = item
                .try_map(|k| {
                    Ok::<_, ()>(match (i, k) {
                        (0, 0) | (1, 4) => Slot::Local(0, 0),
                        (0, 2) | (1, 8) => Slot::Local(1, 0),
                        (0, 1) | (1, 5) => Slot::Result(0),
                        (_, 11..) => Slot::Variable(k),
                        _ => panic!("foreign slot {k} in {i}"),
                    })
                })
                .unwrap();
            scope.sites[i].push(bound);
        }
        let result = Program::compile_with_demands(functions(self.cycle), scope);
        let Some(expected) = self.entries else {
            assert!(
                matches!(result, Err(e) if e.error == yu_core::recursive::branch::Error::Inconsistent)
            );
            return false;
        };
        let p = result.unwrap();
        let kinds = [Base::Int, Base::Bool, Base::Str, Base::Rat, Base::Float];
        let values = [
            Value::Num(7.into()),
            Value::Bit(false),
            Value::Text("x".into()),
            Value::Rat(yu_core::recursive::branch::Rational::new(1.into(), 2.into()).unwrap()),
            Value::float(0.5),
        ];
        assert_eq!(expected.len(), 2 * kinds.len());
        let vm = serde_json::from_slice::<yu_core::recursive::branch::Image>(
            &serde_json::to_vec(p.image()).unwrap(),
        )
        .unwrap()
        .link()
        .unwrap();
        for (n, want) in expected.into_iter().enumerate() {
            let (i, a) = (n / kinds.len(), n % kinds.len());
            let entry = p.image().entry(i, kinds[a]);
            assert_eq!(
                entry.map(|e| kinds.map(|k| e.returns.contains(k))),
                want,
                "entry {i}/{a}"
            );
            let returned = if i == 0 {
                values[a].clone()
            } else {
                Value::Num(1.into())
            };
            assert_eq!(
                vm.run(i, values[a].clone(), 8),
                want.map(|_| Exit::Return(Outcome::Value(returned)))
            );
        }
        true
    }
}
