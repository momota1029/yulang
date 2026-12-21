use super::*;

impl<const TRACE: bool> Machine<'_, TRACE> {
    pub(super) fn width(&self, rule: &Width) -> Run<V> {
        let mut bound = rule.lower;
        let owner;
        let called = if rule.owner == Src::Local(0) {
            &self.regs[self.base]
        } else {
            owner = self.read(rule.owner)?;
            &owner
        };
        let incoming = match called {
            V::Closure(_, f) => match f.captures.get(rule.slot) {
                Some(V::Width(_, w)) => *w,
                _ => None,
            },
            _ => None,
        };
        if let Some(tag) = incoming {
            bound = bound.lub(Union::atom(tag));
        }
        for &x in rule.inputs.slice(self.p) {
            let input = match self.read(x)? {
                V::Width(quotient, _) => quotient,
                V::Small(_) => Union::atom(Base::Int),
                V::Float(_) => Union::atom(Base::Float),
                V::Scalar(v) => Union::atom(v.kind()),
                V::Bit(_) => Union::atom(Base::Bool),
                _ => continue,
            };
            bound = bound.lub(input);
        }
        let selected = bound.sole_atom().filter(|b| {
            (rule.shared || incoming.is_some()) && matches!(b, Base::Rat | Base::Float)
        });
        // A later demand can depend on this division's result. It is
        // at least rational even when both inputs are integral.
        Ok(V::Width(bound.lub(Union::atom(Base::Rat)), selected))
    }
}
