//! Concrete instances of a solved open signature. The solver itself
//! works on row variables, so it never enumerates an actual callback row.
use super::*;
use crate::effect::{Mark, infer::Row};

/// The rows visible on the inside of the fresh boundary, and the rows
/// released by each successive strict application in the caller.
#[derive(Debug)]
pub struct Activation {
    pub protected: Vec<Row>,
    pub steps: Vec<Row>,
}

impl Scheme {
    /// Substitute finite signed rows in order of first occurrence in
    /// the type. Supply one argument computation row for each curried
    /// stage to activate. A partial application doesn't run later stages.
    pub fn activate(&self, callbacks: &[Row], arguments: &[Row]) -> Option<Activation> {
        let mut formal = HashMap::new();
        self.ty.formals(&mut formal);
        if formal.len() != callbacks.len() {
            return None;
        }
        let protected: Vec<Row> = callbacks
            .iter()
            .map(|row| row.iter().map(enter).collect())
            .collect();
        let mut steps = Vec::new();
        let mut ty = &self.ty;
        for arg in arguments {
            let Ty::Arrow(_, row, result) = ty else {
                return None;
            };
            let mut now = arg.clone();
            for atom in row {
                match atom {
                    Atom::Tail(i) => now.extend(protected[formal[i]].iter().map(release)),
                    Atom::Op(op) => {
                        now.insert(Mark {
                            parent: op.parent,
                            op: op.op,
                            weight: Vec::new(),
                        });
                    }
                }
            }
            steps.push(now);
            ty = result;
        }
        Some(Activation { protected, steps })
    }
}

impl Ty {
    fn formals(&self, vars: &mut HashMap<Id, usize>) {
        if let Self::Arrow(a, row, b) = self {
            a.formals(vars);
            for atom in row {
                if let Atom::Tail(i) = atom {
                    let fresh = vars.len();
                    vars.entry(*i).or_insert(fresh);
                }
            }
            b.formals(vars);
        }
    }
}

// Fin.cons a new coordinate. In particular an outer -1 cannot cancel
// this protection. Removing the coordinate after release is exact
// because these strict schemes only forward the original tail.
fn enter(m: &Mark) -> Mark {
    let mut m = m.clone();
    m.weight.insert(0, 1);
    m
}

fn release(m: &Mark) -> Mark {
    let mut m = m.clone();
    m.weight[0] -= 1;
    debug_assert_eq!(m.weight[0], 0);
    m.weight.remove(0);
    m
}
