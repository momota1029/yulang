//! §7. Names belong to a single public type. Never print a port number,
//! operation index, or the coordinates of a hygiene boundary.
use super::*;
use std::{collections::HashSet, fmt};

impl fmt::Display for Scheme {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut names = Names::default();
        names.observe(&self.ty);
        f.write_str(&names.ty(&self.ty, true))
    }
}

#[derive(Default)]
struct Names {
    live: HashSet<Id>,
    values: HashMap<Id, String>,
    tails: HashMap<Id, String>,
}

impl Names {
    fn observe(&mut self, t: &Ty) {
        match t {
            Ty::Arrow(a, _, b) => {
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
                let letter = b"abcdfghijklmnopqrstuvwxyz"[n % 25] as char;
                if n < 25 {
                    format!("'{letter}")
                } else {
                    format!("'{letter}{}", n / 25)
                }
            })
            .clone()
    }

    fn row(&mut self, row: &[Atom], pos: bool) -> String {
        if row.is_empty() {
            return String::new();
        }
        let mut items = Vec::new();
        let mut concrete = Vec::new();
        for atom in row {
            match atom {
                Atom::Tail(i) => {
                    let n = self.tails.len();
                    let name = self.tails.entry(*i).or_insert_with(|| {
                        if n == 0 {
                            "'e".into()
                        } else {
                            format!("'e{n}")
                        }
                    });
                    items.push(if pos {
                        format!("{name}?")
                    } else {
                        name.clone()
                    });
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

    fn ty(&mut self, t: &Ty, pos: bool) -> String {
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
                let arg = self.ty(a, !pos);
                let arg = if matches!(a.as_ref(), Ty::Arrow(..)) {
                    format!("({arg})")
                } else {
                    arg
                };
                let row = self.row(r, pos);
                let result = self.ty(b, pos);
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
