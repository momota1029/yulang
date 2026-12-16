use super::*;
use std::cell::Cell;

struct TestInputs {
    calls: Cell<usize>,
    fixed: Dictionary,
    projected: Dictionary,
}

impl Inputs<usize> for TestInputs {
    fn identity(&self, input: usize) -> usize {
        input
    }
    fn nominal(&self, input: usize) -> Option<(usize, usize)> {
        Some(match input {
            0 | 1 => (2, 0),
            2 | 3 => (3, 1),
            _ => (4, 0),
        })
    }
    fn lookup(
        &self,
        input: usize,
        role: u64,
        key: InputKey,
    ) -> Result<Found<'_, usize>, Selection> {
        self.calls.set(self.calls.get() + 1);
        if role != 1 || key != InputKey::Unary || input >= 4 {
            return Err(Selection::Missing);
        }
        Ok(Found::Rule(if input < 2 {
            &self.fixed
        } else {
            &self.projected
        }))
    }
    fn parameter(&self, input: usize, index: usize) -> Result<usize, Selection> {
        assert!(matches!(input, 2 | 3) && index == 0);
        Ok(input + 10)
    }
    fn atom(&self, _: usize) -> Result<Base, Selection> {
        unreachable!()
    }
}

#[test]
fn share_only_complete_receivers_with_the_same_role_and_key() {
    let rule = |column| Dictionary {
        output: Some(Output::Direct(column)),
        needs: Arc::from([]),
        rows: Arc::from([]),
        bodies: HashMap::new(),
    };
    let env = TestInputs {
        calls: Cell::new(0),
        fixed: rule(Column::Fixed(Base::Str)),
        projected: rule(Column::Parameter(0)),
    };
    let mut done = Completed::new();
    let mut get = |i, role, key| resolve_in(&env, i, role, key, |_| unreachable!(), &mut done);
    for i in [0, 1] {
        assert!(matches!(
            get(i, 1, InputKey::Unary).map(|a| a.value),
            Ok(Some(ValueOf::Fixed(Base::Str)))
        ));
    }
    assert_eq!(env.calls.get(), 1);
    for i in [2, 3] {
        assert!(matches!(get(i, 1, InputKey::Unary).map(|a| a.value),
            Ok(Some(ValueOf::Input(p))) if p == i+10));
    }
    assert!(matches!(
        get(1, 2, InputKey::Unary),
        Err(Selection::Missing)
    ));
    assert!(matches!(
        get(1, 1, InputKey::Fixed(Base::Int)),
        Err(Selection::Missing)
    ));
    assert!(matches!(
        get(4, 1, InputKey::Unary),
        Err(Selection::Missing)
    ));
}
