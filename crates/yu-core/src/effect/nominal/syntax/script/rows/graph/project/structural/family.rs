//! Route indices refer to unspecialized graph exchanges. At a return
//! the value ports are gone. Record their actual types as children in
//! the order specified by Structural.Family.children.
use super::*;

fn optional<T: std::fmt::Debug>(x: Option<T>) -> String {
    x.map_or_else(|| "none".into(), |v| format!("some {v:?}"))
}

impl Symbols {
    fn site<T>(&mut self, x: &Exchange<T>, payload: String, reply: String) -> String {
        let next = self.names.len();
        let name = *self.names.entry(x.family.name.clone()).or_insert(next);
        format!(
            "⟨{name},{},{:?},{},{},{payload},{reply},{:?}⟩",
            x.family.arity,
            x.key,
            optional(x.action),
            x.consumed,
            x.callbacks
        )
    }

    pub(super) fn routes(&mut self, g: &Graph) -> String {
        let Some(r) = &g.families else {
            return "⟨[],[],[],[]⟩".into();
        };
        let mut raw = |x: &Exchange<Id>| self.site(x, optional(x.payload), optional(x.reply));
        let requests = r
            .requests
            .iter()
            .map(|(_, x)| raw(x))
            .collect::<Vec<_>>()
            .join(",");
        let arms = r.arms.iter().map(raw).collect::<Vec<_>>().join(",");
        let mut outgoing: Vec<_> = r.outgoing().iter().collect();
        outgoing.sort_unstable();
        let mut incoming: Vec<_> = r.incoming().iter().collect();
        incoming.sort_unstable();
        format!("⟨[{requests}],[{arms}],{outgoing:?},{incoming:?}⟩")
    }

    fn sites(&mut self, xs: &[Exchange<Ty>], children: &mut Vec<String>) -> String {
        let mut sites = Vec::with_capacity(xs.len());
        for x in xs {
            let mut read = |end: &Option<(usize, Ty)>| {
                optional(end.as_ref().map(|(slot, ty)| {
                    children.push(self.ty(ty));
                    *slot
                }))
            };
            let payload = read(&x.payload);
            let reply = read(&x.reply);
            sites.push(self.site(x, payload, reply));
        }
        sites.join(",")
    }

    pub(super) fn packets(&mut self, a: &ArrowRows, children: &mut Vec<String>) -> String {
        let sites = self.sites(&a.families, children);
        let packets = a
            .packets
            .iter()
            .map(|p| {
                let atoms = self.atoms(&p.atoms);
                let nested = self.sites(&p.sites, children);
                format!("⟨{},{atoms},[{nested}]⟩", p.id)
            })
            .collect::<Vec<_>>()
            .join(",");
        format!("⟨[{sites}],[{packets}]⟩")
    }
}
