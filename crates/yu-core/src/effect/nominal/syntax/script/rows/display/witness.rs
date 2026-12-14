//! §7.3. Compare the arrow ports with the variables left in the actual
//! text. Do not reuse the printer's table of co-occurring positions.
use super::*;

impl Scheme {
    // One reply-only operation, observed in a scalar or a tuple.
    // Read the positions from the raw scheme, the names from the text.
    pub(in super::super) fn reply_witness(&self) -> Option<String> {
        let Ty::Arrow(_, row, out) = &self.ty else {
            return None;
        };
        let mut names = Names::default();
        self.observe_scheme(&mut names);
        let text = names.ty(&self.ty);
        assert_eq!(text, self.to_string());
        let (_, range) = text.split_once(" -> [")?;
        let (action, result) = range.split_once("] ")?;
        let key = row.families.first()?.key;
        let mut labels = vec![];
        let mut ports = vec![];
        for s in &row.families {
            let Some((0, Ty::Input(id, None))) = &s.reply else {
                return None;
            };
            if s.key != key || s.action.is_some() || s.payload.is_some() || s.consumed {
                return None;
            }
            labels.push((*id, names.value(*id)));
            ports.push(*id);
        }
        let mut sites = vec![site(&ports, action)];
        let mut observe = |t: &Ty, text: &str| {
            let Ty::Output(ids, bound) = t else {
                return None;
            };
            if *bound != Bound::NEVER {
                return None;
            }
            sites.push(site(ids, text));
            Some(())
        };
        match out.as_ref() {
            Ty::Product(fields, _) if product::tuple(fields) => {
                let mut parts = result.strip_prefix('(')?.strip_suffix(')')?.split(", ");
                for field in fields.values() {
                    observe(field, parts.next()?)?;
                }
                if parts.next().is_some() {
                    return None;
                }
            }
            t => observe(t, result)?,
        }
        Some(format!("⟨{labels:?},[{}]⟩", sites.join(",")))
    }

    pub(in super::super) fn display_witness(&self) -> Option<String> {
        if self.stored.is_some()
            || !self.arithmetic.is_empty()
            || !self.elements.is_empty()
            || !self.displays.is_empty()
        {
            return None;
        }
        let mut names = Names {
            parameters: self.has_origins.then(HashSet::new),
            ..Names::default()
        };
        self.observe_scheme(&mut names);
        let text = names.ty(&self.ty);
        assert_eq!(text, self.to_string());
        let mut rest = text.as_str();

        // One choice of computation parameter, with any number of
        // subsequent curried arrows. The selector itself is strict.
        let mut ty = &self.ty;
        let mut ports = Vec::new();
        let mut labels = Vec::new();
        let mut sites = Vec::new();
        while let Ty::Arrow(arg, row, next) = ty {
            if !matches!(arg.as_ref(), Ty::Input(..) | Ty::Product(..)) {
                return None;
            }
            let (domain, range) = rest.split_once(" -> ")?;
            let input = domain.split_once(" [");
            if row.arguments.is_empty() != input.is_none() {
                return None;
            }
            if let Some((_, filters)) = input {
                if !ports.is_empty() || row.arguments.len() < 2 {
                    return None;
                }
                for (id, _) in &row.arguments {
                    let representative = names.cooccur.get(id).unwrap_or(id);
                    labels.push((*id, names.tails.get(representative)?.clone()));
                    ports.push(*id);
                }
                sites.push(site(&ports, filters.strip_suffix(']')?));
            }
            rest = range;
            if let Some(shown) = range.strip_prefix('[') {
                let (shown, suffix) = shown.split_once("] ")?;
                rest = suffix;
                let mut ids = Vec::new();
                for atom in &row.result {
                    let Atom::Return(i, Transport::Call, _, None) = atom else {
                        return None;
                    };
                    if !ports.contains(i) {
                        return None;
                    }
                    ids.push(*i);
                }
                ids.sort_by_key(|i| ports.iter().position(|p| p == i));
                sites.push(site(&ids, shown));
            } else if !row.result.is_empty() {
                return None;
            }
            ty = next;
        }
        if ports.is_empty() || rest.contains(" -> ") {
            return None;
        }
        Some(format!("⟨{labels:?},[{}]⟩", sites.join(",")))
    }
}

fn site(ids: &[Id], printed: &str) -> String {
    let labels: Vec<_> = printed
        .split(['[', ']', '(', ')', '|', ',', ' '])
        .filter(|s| s.starts_with('\''))
        .collect();
    format!("⟨{ids:?},{labels:?}⟩")
}
