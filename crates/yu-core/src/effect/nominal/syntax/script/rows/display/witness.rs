//! §7.3. Compare the arrow ports with the variables left in the actual
//! text. Do not reuse the printer's table of co-occurring positions.
use super::*;

impl Scheme {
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
        names.observe(&self.ty);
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
        .split(['[', ']', ',', ' '])
        .filter(|s| s.starts_with('\''))
        .collect();
    format!("⟨{ids:?},{labels:?}⟩")
}
