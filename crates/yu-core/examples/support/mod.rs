use yu_core::interval::{Term, TypeRef, View};

// None denotes rejection. A closed, solvable problem has Some([]).
pub type Witness = Vec<(u64, Term)>;

pub fn agrees(actual: TypeRef<'_>, expected: &Term) -> bool {
    match (actual.view(), expected) {
        (View::Any, Term::Any) => true,
        (View::Atom(a), Term::Atom(b)) => a == *b,
        (View::Field(k, x), Term::Field(l, y)) => k == l && agrees(x, y),
        (View::Arr(a, b), Term::Arr(x, y)) => agrees(a, x) && agrees(b, y),
        _ => false,
    }
}
