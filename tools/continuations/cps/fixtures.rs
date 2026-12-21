//! Term-level inputs shared by both engines. The bytecode represents
//! the observations before arithmetic by pairs of actual returned words.
use super::{Boundary, Key, Op, Permission, Term, Value, Word};
use Op::*;

pub const A: Key = (1, 0);
pub const B: Key = (1, 1);

pub fn int(i: i32) -> Word {
    Word::Scalar(Value::Num(i.into()))
}
pub fn num(i: i32) -> Op {
    Lit(int(i))
}

pub fn pure() -> Term {
    let mut ops = vec![num(1), Var(0)];
    let mut x = 1;
    for _ in 0..12 {
        ops.push(Pair(x, 0));
        ops.push(Fst(x + 1));
        x += 2;
    }
    ops.push(LetE(0, x));
    Term::new(ops).unwrap()
}

// g h = catch (get(), h ()) with get(_,k) -> k
// let k = g (fun _ -> get()) in (catch7 (k 1), catch8 (k 2))
pub fn escape() -> Term {
    Term::new(vec![
        Lit(Word::Unit),
        Request(A, 0),
        Var(0),
        App(2, 0),
        Pair(1, 3),
        Var(1),
        Handler(A, 4, 2, 5),
        Lam(6),
        Lam(1),
        App(7, 8),
        num(1),
        App(2, 10),
        num(7),
        App(5, 12),
        Handler(A, 11, 2, 13),
        num(2),
        App(2, 15),
        num(8),
        App(5, 17),
        Handler(A, 16, 2, 18),
        Pair(14, 19),
        LetE(9, 20),
    ])
    .unwrap()
}

// The argument to k issues B. Its own continuation includes the
// pending transfer to k. Answer B twice with two different arguments.
pub fn interrupted(depth: usize) -> Term {
    let mut ops = vec![
        Lit(Word::Unit),
        Request(A, 0),
        num(10),
        Pair(1, 2),
        Var(0),
        Var(1),
        Handler(A, 3, 4, 5),
        Request(B, 0),
        App(4, 7),
        num(3),
        num(4),
        App(5, 9),
        App(5, 10),
        Pair(11, 12),
    ];
    let mut body = 8;
    for _ in 0..depth {
        ops.push(Handler(A, body, 4, 5));
        body = ops.len() - 1;
    }
    ops.push(Handler(B, body, 4, 13));
    ops.push(LetE(6, ops.len() - 1));
    Term::new(ops).unwrap()
}

// One saved suffix, two emissions of A. Only the first crosses a
// protect before the inner catch. The matching release is outside it.
pub fn protected() -> Term {
    Term::new(vec![
        Lit(Word::Unit),
        Request(A, 0),
        Var(0),
        Var(1),
        Op::Boundary(Boundary::Protect(42, Permission::Hidden), 1),
        Pair(4, 1),
        Pair(1, 5),
        Handler(A, 6, 2, 3),
        num(1),
        App(2, 8),
        num(7),
        App(3, 10),
        Handler(A, 9, 2, 11),
        Op::Boundary(Boundary::Release(42, Permission::Hidden), 12),
        num(5),
        App(3, 14),
        Handler(A, 13, 2, 15),
        LetE(7, 16),
    ])
    .unwrap()
}

// Same parent, different operation. All skipped handlers must be
// present again when the arm resumes, including their return arms.
pub fn deep(depth: usize) -> Term {
    let mut ops = vec![
        Lit(Word::Unit),
        Request(A, 0),
        Var(0),
        Var(1),
        num(9),
        App(3, 4),
    ];
    let mut body = 1;
    for _ in 0..depth {
        ops.push(Handler(B, body, 2, 5));
        body = ops.len() - 1;
    }
    ops.push(Handler(A, body, 2, 5));
    Term::new(ops).unwrap()
}

// The first A escapes with a B handler between the pair and A.
// On each invocation B must still answer 9. A must reach the new caller.
pub fn reenter(next: Key) -> Term {
    Term::new(vec![
        Lit(Word::Unit),
        Request(A, 0),
        Request(next, 0),
        Pair(1, 2),
        Var(0),
        Var(1),
        num(9),
        App(5, 6),
        Handler(B, 3, 4, 7),
        Handler(A, 8, 4, 5),
        num(1),
        App(4, 10),
        num(7),
        App(5, 12),
        Handler(next, 11, 4, 13),
        num(2),
        App(4, 15),
        num(8),
        App(5, 17),
        Handler(next, 16, 4, 18),
        Pair(14, 19),
        LetE(9, 20),
    ])
    .unwrap()
}

// First capture a pair's return label and 'depth' unrelated handlers.
// When called, k issues B. Its new continuation consists of the saved
// handlers and a fresh Finish(Pair). B can discard or consume this suffix.
pub fn recapture(depth: usize, consume: bool) -> Term {
    let mut ops = vec![
        Lit(Word::Unit),
        Request(A, 0),
        Request(B, 0),
        Pair(1, 2),
        Var(0),
        Var(1),
    ];
    let mut body = 3;
    for _ in 0..depth {
        ops.push(Handler((2, 0), body, 4, 5));
        body = ops.len() - 1;
    }
    ops.push(Handler(A, body, 4, 5));
    let first = ops.len() - 1;
    let [left, right] = [1, 2].map(|x| {
        ops.push(num(x));
        ops.push(App(4, ops.len() - 1));
        let invoke = ops.len() - 1;
        ops.push(num(x + 6));
        if consume {
            ops.push(App(5, ops.len() - 1));
        }
        ops.push(Handler(B, invoke, 4, ops.len() - 1));
        ops.len() - 1
    });
    ops.push(Pair(left, right));
    ops.push(LetE(first, ops.len() - 1));
    Term::new(ops).unwrap()
}

// B is just inside many older frames. Re-capturing at B retains one
// borrowed handler and one freshly pushed frame above it.
pub fn trim(depth: usize) -> Term {
    let other = (2, 0);
    let mut ops = vec![
        Lit(Word::Unit),
        Request(A, 0),
        Request(B, 0),
        Pair(1, 2),
        Var(0),
        Var(1),
        num(7),
        App(5, 6),
        Handler(other, 3, 4, 5),
        Handler(B, 8, 4, 7),
    ];
    for _ in 0..depth {
        ops.push(Handler(other, ops.len() - 1, 4, 5));
    }
    ops.push(Handler(A, ops.len() - 1, 4, 5));
    let first = ops.len() - 1;
    ops.push(num(1));
    ops.push(App(4, ops.len() - 1));
    ops.push(LetE(first, ops.len() - 1));
    Term::new(ops).unwrap()
}
