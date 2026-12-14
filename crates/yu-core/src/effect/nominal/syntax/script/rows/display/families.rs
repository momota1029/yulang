//! §5.1a. One public entry per parent. Keep operation, origin and
//! direction in the scheme even when both positions have one spelling.
use super::*;

#[derive(Default)]
struct Interval<'a> {
    vars: Vec<Id>,
    lower: Bound,
    upper: Option<Bound>,
    other: Vec<&'a Ty>,
}

impl<'a> Interval<'a> {
    fn add(&mut self, ty: &'a Ty) {
        match ty {
            Ty::Input(i, upper) => {
                self.vars.push(*i);
                if let Some(b) = upper {
                    self.upper = Some(self.upper.map_or(*b, |a| a.meet(*b)));
                }
            }
            Ty::Output(vars, b) => {
                self.vars.extend(vars);
                self.lower = self.lower.join(*b);
            }
            _ => self.other.push(ty),
        }
    }

    fn render(mut self, names: &mut Names) -> String {
        self.vars.sort_unstable();
        self.vars.dedup();
        let mut parts = Vec::new();
        for v in self.vars {
            let label = names.value(v);
            if !parts.contains(&label) {
                parts.push(label);
            }
        }
        if self.lower != Bound::NEVER {
            parts.push(self.lower.to_string());
        }
        for ty in self.other {
            let text = names.ty(ty);
            if !parts.contains(&text) {
                parts.push(text);
            }
        }
        if parts.is_empty() {
            return "_".into();
        }
        let mut text = parts.join(" | ");
        if let Some(b) = self.upper {
            text += &format!(" & {b}");
        }
        if parts.len() > 1 || self.upper.is_some() || text.contains(" | ") {
            format!("({text})")
        } else if text.contains(' ') {
            format!(" ({text})")
        } else {
            format!(" {text}")
        }
    }
}

impl Names {
    pub(super) fn observe_families(&mut self, sites: &[Exchange<Ty>]) {
        self.multiple_replies |= sites.len() > 1
            && sites
                .iter()
                .filter_map(Exchange::free_reply)
                .nth(1)
                .is_some();
        for site in sites {
            for (_, ty) in site.payload.iter().chain(&site.reply) {
                self.observe(ty);
            }
            // A lone unconstrained response at the same parameter
            // already includes its payload's variable (§5.1a).
            if site.action.is_none()
                && let (Some((i, Ty::Output(xs, b))), Some((j, Ty::Input(y, None)))) =
                    (&site.payload, &site.reply)
                && i == j
                && *b == Bound::NEVER
                && let [x] = xs.as_slice()
                && x != y
            {
                self.aliases.insert(*y, *x);
            }
        }
    }

    pub(super) fn families(&mut self, id: Id, grant: &Grant, sites: &[Exchange<Ty>]) -> String {
        if sites.is_empty() {
            return grant.names.join(", ");
        }
        grant
            .names
            .iter()
            .map(|name| {
                self.family(
                    name,
                    sites.iter().filter(|s| {
                        s.action == Some(id)
                            && name.split_whitespace().next() == Some(s.family.name.as_str())
                    }),
                )
            })
            .collect::<Vec<_>>()
            .join(", ")
    }

    pub(super) fn family<'a>(
        &mut self,
        fallback: &str,
        mut sites: impl Iterator<Item = &'a Exchange<Ty>>,
    ) -> String {
        let Some(first) = sites.next() else {
            return fallback.to_owned();
        };
        let mut slots: Vec<_> = (0..first.family.arity)
            .map(|_| Interval::default())
            .collect();
        for s in std::iter::once(first).chain(sites) {
            for (i, ty) in s.payload.iter().chain(&s.reply) {
                slots[*i].add(ty);
            }
        }
        let mut text = first.family.name.clone();
        for slot in slots {
            let arg = slot.render(self);
            if arg == "_" {
                text.push(' ');
            }
            text.push_str(&arg);
        }
        text
    }
}
