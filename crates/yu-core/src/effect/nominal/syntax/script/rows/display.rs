//! §7. Names belong to a single public type. Never print a port number,
//! operation index, or the coordinates of a hygiene boundary.
use super::*;
use std::{collections::HashSet, fmt};

impl fmt::Display for Scheme {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut names = Names::default();
        names.observe(&self.ty);
        f.write_str(&names.ty(&self.ty))
    }
}

#[derive(Default)]
struct Names {
    live: HashSet<Id>,
    values: HashMap<Id, String>,
    tails: HashMap<Id, String>,
    consumers: HashSet<Id>,
    inputs: HashSet<Id>,
    next: [usize; 2],
}

impl Names {
    fn observe(&mut self, t: &Ty) {
        match t {
            Ty::Arrow(a, row, b) => {
                for atom in row {
                    if let Atom::Import(i, _, args) = atom
                        && !args.is_empty()
                    {
                        self.consumers.insert(*i);
                        self.inputs.extend(args);
                    }
                }
                self.observe(a);
                self.observe(b);
            }
            Ty::Output(ids, _) => self.live.extend(ids),
            Ty::Input(..) => {}
        }
    }

    fn value(&mut self, i: Id) -> String {
        let n = self.values.len();
        self.values
            .entry(i)
            .or_insert_with(|| {
                // Reserve e, e1, ... for effect variables.
                let letters: &[u8] = if self.consumers.is_empty() {
                    b"abcdfghijklmnopqrstuvwxyz"
                } else {
                    b"abcfghijklmnopqrstuvwxyz"
                };
                let letter = letters[n % letters.len()] as char;
                if n < letters.len() {
                    format!("'{letter}")
                } else {
                    format!("'{letter}{}", n / letters.len())
                }
            })
            .clone()
    }

    fn tail(&mut self, i: Id) -> String {
        self.tails
            .entry(i)
            .or_insert_with(|| {
                let consumer = self.consumers.contains(&i) && !self.inputs.contains(&i);
                let initial = if consumer { "'d" } else { "'e" };
                let n = &mut self.next[usize::from(consumer)];
                *n += 1;
                if *n == 1 {
                    initial.into()
                } else {
                    format!("{initial}{}", *n - 1)
                }
            })
            .clone()
    }

    fn row(&mut self, row: &[Atom]) -> String {
        if row.is_empty() {
            return String::new();
        }
        let mut items = Vec::new();
        let mut concrete = Vec::new();
        for atom in row {
            match atom {
                Atom::Import(i, grant, _) => {
                    let name = self.tail(*i);
                    items.push(if grant.names.is_empty() {
                        name
                    } else {
                        format!("{name}[{}]", grant.names.join(", "))
                    });
                }
                Atom::Return(i, view, ..) => {
                    let name = self.tail(*i);
                    items.push(
                        if *view == Covariant::Released && !self.consumers.contains(i) {
                            format!("{name}?")
                        } else {
                            name
                        },
                    );
                }
                Atom::Op(op) => concrete.push(op.name.clone()),
            }
        }
        items.sort_by(|a, b| (a.len(), a).cmp(&(b.len(), b)));
        concrete.sort();
        concrete.dedup();
        items.extend(concrete);
        format!("[{}] ", items.join(", "))
    }

    fn ty(&mut self, t: &Ty) -> String {
        match t {
            Ty::Input(i, upper) => match (self.live.contains(i), upper) {
                (true, None) => self.value(*i),
                (true, Some(b)) => format!("({} & {})", self.value(*i), b),
                (false, None) => "any".into(),
                (false, Some(b)) => b.to_string(),
            },
            Ty::Output(vars, b) => {
                let mut parts: Vec<_> = vars.iter().map(|&i| self.value(i)).collect();
                if *b != Bound::default() || parts.is_empty() {
                    parts.push(b.to_string());
                }
                if parts.len() == 1 {
                    parts.pop().unwrap()
                } else {
                    format!("({})", parts.join(" | "))
                }
            }
            Ty::Arrow(a, r, b) => {
                let arg = self.ty(a);
                let arg = if matches!(a.as_ref(), Ty::Arrow(..)) {
                    format!("({arg})")
                } else {
                    arg
                };
                let arg = match r.as_slice() {
                    [Atom::Import(_, _, inputs)] if !inputs.is_empty() => {
                        let mut names: Vec<_> = inputs.iter().map(|&i| self.tail(i)).collect();
                        names.sort();
                        format!("{arg} [{}]", names.join(", "))
                    }
                    _ => arg,
                };
                let row = self.row(r);
                let result = self.ty(b);
                format!("{arg} -> {row}{result}")
            }
        }
    }
}

impl fmt::Display for Bound {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match (self.0, self.1) {
            (Union::NEVER, true) => f.write_str("()"),
            (u, true) => write!(f, "({u} | ())"),
            (u, false) => u.fmt(f),
        }
    }
}
