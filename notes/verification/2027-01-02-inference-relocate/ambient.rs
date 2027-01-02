//! Slot identities at entry. Opaque values are marked, never opened by
//! evaluating user code. Repeated slots retain all their visible aliases.
use super::*;

#[derive(Default)]
pub(super) struct Ambient {
    pub(super) slots: HashMap<usize, Vec<String>>,
    pub(super) values: HashMap<String, usize>,
    pub(super) opaque: bool,
    pub(super) aliases: bool,
    visits: usize,
}
impl Ambient {
    fn bind(&mut self, key: String, slot: usize) {
        self.aliases |= self.slots.contains_key(&slot);
        self.values.insert(key.clone(), slot);
        self.slots.entry(slot).or_default().push(key);
    }
    pub(super) fn collect(&mut self, env: &Env, site: &Node, base: &str, depth: usize) {
        let mut entries = env.names.iter().collect::<Vec<_>>();
        if let Some(peers) = &env.peers {
            for (k, v) in peers.iter() {
                if env.names.get(k).is_none() {
                    entries.push((k.as_str(), v));
                }
            }
        }
        entries.sort_unstable_by_key(|x| x.0);
        for (key, v) in entries {
            if self.visits >= 512 {
                self.opaque = true;
                break;
            }
            self.value(v, site, format!("{base}/{key:?}"), depth);
        }
    }

    fn value(&mut self, v: &Data, site: &Node, key: String, depth: usize) {
        if self.visits >= 512 || depth > 10 {
            self.opaque = true;
            return;
        }
        self.visits += 1;
        match v {
            Data::Scalar(_, Expr::Read(i)) | Data::Inferred(Expr::Read(i), _) if *i > 0 => {
                self.bind(key, i - 1)
            }
            Data::Scalar(_, Expr::Literal(_)) | Data::Inferred(Expr::Literal(_), _) => (),
            Data::Sequence(i) => self.bind(key, *i),
            Data::Columns(xs) if xs.len() <= 128 => {
                for (i, &slot) in xs.iter().enumerate() {
                    self.bind(format!("{key}/column{i}"), slot)
                }
            }
            Data::Tuple(xs) if xs.len() <= 128 => {
                for (i, x) in xs.iter().enumerate() {
                    self.value(x, site, format!("{key}/{i}"), depth + 1)
                }
            }
            Data::Record(_, xs) if xs.len() <= 128 => {
                let mut pairs = xs.iter().collect::<Vec<_>>();
                pairs.sort_unstable_by(|a, b| a.0.cmp(b.0));
                for (field, x) in pairs {
                    self.value(x, site, format!("{key}/field{field:?}"), depth + 1)
                }
            }
            Data::Cell(r) => {
                if let Expr::Read(i) = &r.selected
                    && *i > 0
                {
                    self.bind(format!("{key}/selector"), i - 1);
                }
                if let Some(cell) = r.single_storage(site) {
                    self.value(cell.slots, site, format!("{key}/storage"), depth + 1)
                } else {
                    self.opaque = true;
                }
            }
            Data::Dense(v) => {
                self.bind(format!("{key}/data"), v.data);
                if let Some(i) = v.rows {
                    self.bind(format!("{key}/rows"), i)
                }
            }
            Data::Range(r) => {
                self.opaque = true;
                if let Some(i) = r.checked_start {
                    self.bind(format!("{key}/checked"), i)
                }
                for (part, x) in [
                    ("start", Some(&r.start)),
                    ("end", r.end.as_ref()),
                    ("bounded", r.bounded.as_ref()),
                ] {
                    if let Some(Expr::Read(i)) = x
                        && *i > 0
                    {
                        self.bind(format!("{key}/{part}"), i - 1)
                    }
                }
            }
            Data::Callback(c) => {
                self.opaque = true;
                self.value(&c.callee, site, format!("{key}/callback"), depth + 1)
            }
            Data::Partial(p) => {
                self.opaque = true;
                self.collect(&p.local, site, &format!("{key}/partial"), depth + 1)
            }
            Data::Lambda(e, ..) | Data::Thunk(e, ..) | Data::Continuation(e, ..) => {
                self.opaque = true;
                self.collect(e, site, &format!("{key}/closure"), depth + 1)
            }
            _ => self.opaque = true,
        }
    }
}
