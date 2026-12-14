//! §7. Names belong to a single public type. Never print a port number,
//! operation index, or the coordinates of a hygiene boundary.
use super::*;
use std::{collections::HashSet, fmt};

impl fmt::Display for Scheme {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut names = Names {
            parameters: self.has_origins.then(HashSet::new),
            ..Names::default()
        };
        names.observe(&self.ty);
        for fold in &self.folds {
            names.live.extend(&fold.inputs);
            names.live.insert(fold.item);
            if let Some(public) = &mut names.parameters {
                public.insert(fold.item);
            }
        }
        f.write_str(&names.ty(&self.ty))?;
        for (i, fold) in self.folds.iter().enumerate() {
            f.write_str(if i == 0 { " where " } else { ", " })?;
            let receiver = Ty::Output(fold.inputs.clone(), Bound::default());
            write!(
                f,
                "{}: Fold(item = {})",
                names.ty(&receiver),
                names.ty(&Ty::Input(fold.item, fold.upper))
            )?;
        }
        Ok(())
    }
}

#[derive(Default)]
struct Names {
    live: HashSet<Id>,
    parameters: Option<HashSet<Id>>,
    values: HashMap<Id, String>,
    tails: HashMap<Id, String>,
    consumers: HashSet<Id>,
    inputs: HashSet<Id>,
    arguments: HashSet<Id>,
    residual: HashMap<Id, bool>,
    next: [usize; 3],
}

impl Names {
    fn observe_arrows(&mut self, mut t: &Ty) {
        // A computation can wait for later arguments. Follow the curried
        // result arrows, starting a fresh scope for callbacks and fields.
        let mut grants = HashMap::new();
        while let Ty::Arrow(a, row, b) = t {
            if let Some((i, grant)) = row.argument.as_deref() {
                self.arguments.insert(*i);
                if !grant.keys.is_empty() {
                    grants.insert(*i, grant.keys.as_ref());
                }
            }
            for atom in &row.result {
                if let Atom::Return(i, ..) = atom {
                    self.residual
                        .entry(*i)
                        .and_modify(|unique| *unique = false)
                        .or_insert_with(|| {
                            matches!(atom, Atom::Return(_, Transport::Call, removed, None)
                                if grants.get(i) == Some(&removed.as_slice()))
                        });
                }
                if let Atom::Import(i, _, args) = atom
                    && !args.is_empty()
                {
                    self.consumers.insert(*i);
                    self.inputs.extend(args);
                }
            }
            self.observe(a);
            t = b;
        }
        self.observe(t);
    }

    fn observe(&mut self, t: &Ty) {
        match t {
            Ty::Arrow(..) => self.observe_arrows(t),
            Ty::Output(ids, _) => self.live.extend(ids),
            Ty::Enum(_, item) => self.observe(item),
            Ty::List(center, item, _) => {
                if let Some(public) = &mut self.parameters {
                    public.insert(*center);
                }
                self.observe(item);
            }
            Ty::Union(parts) => {
                for part in parts {
                    self.observe(part);
                }
            }
            Ty::Product(fields, _) => {
                for item in fields.values() {
                    self.observe(item);
                }
            }
            Ty::Input(i, _) => {
                if let Some(public) = &mut self.parameters {
                    public.insert(*i);
                }
            }
        }
    }

    fn value(&mut self, i: Id) -> String {
        let n = self.values.len();
        self.values
            .entry(i)
            .or_insert_with(|| {
                let letters: &[u8] = match (self.consumers.is_empty(), self.arguments.is_empty()) {
                    (true, true) => b"abcdfghijklmnopqrstuvwxyz",
                    (false, true) => b"abcfghijklmnopqrstuvwxyz",
                    (true, false) => b"abcdfghijklmnopqstuvwxyz",
                    (false, false) => b"abcfghijklmnopqstuvwxyz",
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
                let kind = if self.arguments.contains(&i) {
                    2
                } else {
                    usize::from(self.consumers.contains(&i) && !self.inputs.contains(&i))
                };
                let initial = ["'e", "'d", "'r"][kind];
                let n = &mut self.next[kind];
                *n += 1;
                if *n == 1 {
                    initial.into()
                } else {
                    format!("{initial}{}", *n - 1)
                }
            })
            .clone()
    }

    fn granted(&mut self, i: Id, grant: &Grant) -> String {
        let name = self.tail(i);
        if grant.names.is_empty() {
            name
        } else {
            format!("{name}[{}]", grant.names.join(", "))
        }
    }

    // §7.3. Keep the full input when another stage or callback also reads it.
    fn argument(&mut self, i: Id, grant: &Grant) -> String {
        if !self.inputs.contains(&i) && self.residual.get(&i) == Some(&true) {
            return format!("{}, {}", grant.names.join(", "), self.tail(i));
        }
        self.granted(i, grant)
    }

    fn row(&mut self, row: &[Atom]) -> String {
        if row.is_empty() {
            return String::new();
        }
        let mut items = Vec::new();
        let mut concrete = Vec::new();
        for atom in row {
            match atom {
                Atom::Import(i, grant, _) => items.push(self.granted(*i, grant)),
                Atom::Return(i, _, _, plan) => {
                    if let Some(p) = plan
                        && p.conditional(*i)
                    {
                        if p.needs_release(*i) {
                            items.push(format!("{}?", self.tail(*i)));
                        }
                    } else {
                        items.push(self.tail(*i));
                    }
                }
                Atom::Op(op) => concrete.push(op.name.clone()),
            }
        }
        items.sort_by(|a, b| (a.len(), a).cmp(&(b.len(), b)));
        concrete.sort();
        concrete.dedup();
        items.extend(concrete);
        if items.is_empty() {
            return String::new();
        }
        format!("[{}] ", items.join(", "))
    }

    fn ty(&mut self, t: &Ty) -> String {
        match t {
            Ty::Enum(head, _) if matches!(head.owner, Nominal::Struct { unary: false, .. }) => {
                head.name.to_string()
            }
            Ty::List(_, item, _) | Ty::Enum(_, item) => {
                let name = match t {
                    Ty::Enum(head, _) => &*head.name,
                    _ => "list",
                };
                let text = self.ty(item);
                if matches!(item.as_ref(), Ty::Arrow(..) | Ty::List(..) | Ty::Enum(..))
                    || matches!(item.as_ref(), Ty::Output(vars, Bound { scalars: u, unit: false, range: false })
                        if vars.is_empty() && u.has_alternatives())
                {
                    format!("{name} ({text})")
                } else {
                    format!("{name} {text}")
                }
            }
            Ty::Union(parts) => {
                let mut names: Vec<_> = parts.iter().map(|part| self.ty(part)).collect();
                if names.len() == 1 {
                    names.pop().unwrap()
                } else {
                    format!("({})", names.join(" | "))
                }
            }
            Ty::Product(fields, layout) => {
                let mut items: Vec<_> = fields
                    .iter()
                    .map(|(key, v)| {
                        let value = self.ty(v);
                        match key {
                            Field::Name(name) => {
                                let mark = if layout.optional.contains(key) {
                                    "?"
                                } else {
                                    ""
                                };
                                format!("{name}{mark}: {value}")
                            }
                            Field::Index(_) => value,
                        }
                    })
                    .collect();
                if layout.open {
                    items.push("..".into());
                }
                let text = items.join(", ");
                if product::tuple(fields) {
                    let comma = if fields.len() == 1 { "," } else { "" };
                    format!("({text}{comma})")
                } else {
                    format!("{{{text}}}")
                }
            }
            Ty::Input(i, upper) => match (self.live.contains(i), upper) {
                (true, None) => self.value(*i),
                (true, Some(b)) => format!("({} & {})", self.value(*i), b),
                (false, None) => "any".into(),
                (false, Some(b)) => b.to_string(),
            },
            Ty::Output(vars, b) => {
                // The concrete origins kept for reopening a spread may
                // contain other copies of the projected callback input.
                // Only negative leaves of the public tree bind names.
                let mut parts = Vec::with_capacity(vars.len());
                for &i in vars {
                    if self
                        .parameters
                        .as_ref()
                        .is_none_or(|public| public.contains(&i))
                    {
                        parts.push(self.value(i));
                    }
                }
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
                let arg = match (r.argument.as_deref(), r.result.as_slice()) {
                    (Some((i, grant)), _) => {
                        format!("{arg} [{}]", self.argument(*i, grant))
                    }
                    (_, [Atom::Import(_, _, inputs)]) if !inputs.is_empty() => {
                        let mut names: Vec<_> = inputs.iter().map(|&i| self.tail(i)).collect();
                        names.sort();
                        format!("{arg} [{}]", names.join(", "))
                    }
                    _ => arg,
                };
                let row = self.row(&r.result);
                let result = self.ty(b);
                format!("{arg} -> {row}{result}")
            }
        }
    }
}

impl fmt::Display for Bound {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.range {
            let other = Self {
                range: false,
                ..*self
            };
            return if other == Self::default() {
                f.write_str("range")
            } else {
                write!(f, "({other} | range)")
            };
        }
        match (self.scalars, self.unit) {
            (Union::NEVER, true) => f.write_str("()"),
            (u, true) => write!(f, "({u} | ())"),
            (u, false) => u.fmt(f),
        }
    }
}
