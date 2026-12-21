use super::{Block, Op};

// A binding remains distinct from the expression that computed it. Reading
// a strict alias does not repeat any effects of the binding's right side.
#[derive(Clone, Copy, Default)]
pub(super) enum Binding {
    #[default]
    Unknown,
    Bound(usize),
    Scalar,
    Formal(usize),
    Resume(usize),
    Captures,
}

pub(super) fn resolve(source: &[Op], blocks: &[Block]) -> Vec<Binding> {
    use Binding::*;
    use Op::*;
    enum Task {
        Visit(usize, usize),
        Push(Binding),
        Pop(usize),
    }
    use Task::*;
    let mut refs = vec![Unknown; source.len()];
    let mut stack = vec![Visit(source.len() - 1, source.len())];
    let mut env = Vec::new();
    while let Some(task) = stack.pop() {
        let (pc, owner) = match task {
            Push(b) => {
                env.push(b);
                continue;
            }
            Pop(n) => {
                env.truncate(env.len() - n);
                continue;
            }
            Visit(pc, owner) => (pc, owner),
        };
        let at = |i: usize| env.iter().rev().nth(i).copied().unwrap_or(Unknown);
        match source[pc] {
            Var(i) => {
                refs[pc] = match at(i) {
                    Formal(p) | Resume(p) if p != owner => Unknown,
                    Bound(rhs) if rhs >= pc => Unknown,
                    b => b,
                }
            }
            Lam(body) => {
                if blocks[pc]
                    .free
                    .iter()
                    .any(|&i| matches!(at(i), Formal(_) | Resume(_)))
                {
                    refs[pc] = Captures;
                }
                stack.extend([Pop(1), Visit(body, pc), Push(Formal(pc))]);
            }
            LetE(x, y) => stack.extend([Pop(1), Visit(y, owner), Push(Bound(x)), Visit(x, owner)]),
            Handler(_, body, ret, arm) => {
                stack.extend([
                    Pop(2),
                    Visit(arm, owner),
                    Push(Scalar),
                    Push(Resume(owner)),
                    Pop(1),
                    Visit(ret, owner),
                    Push(Unknown),
                    Visit(body, owner),
                ]);
            }
            Branch(x, y, z) => stack.extend([Visit(z, owner), Visit(y, owner), Visit(x, owner)]),
            Pair(x, y) | App(x, y) => stack.extend([Visit(y, owner), Visit(x, owner)]),
            Request(_, x) => stack.push(Visit(x, owner)),
            _ => (),
        }
    }
    refs
}
