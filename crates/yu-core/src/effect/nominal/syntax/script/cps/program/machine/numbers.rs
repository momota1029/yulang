use super::*;

impl<const TRACE: bool> Machine<'_, TRACE> {
    pub(super) fn width(&self, rule: &Width) -> Run<V> {
        let owner;
        let called = if rule.owner == Src::Local(0) {
            &self.regs[self.base]
        } else {
            owner = self.read(rule.owner)?;
            &owner
        };
        let up = match called {
            V::Closure(_, f) => f.captures.as_slice(),
            _ => &[],
        };
        let (bound, selected) = rule.choose::<RuntimeError>(self.p, rule.incoming(up), |x| {
            Ok(match self.read(x)? {
                V::Width(quotient, _) => quotient,
                V::Small(_) => Union::atom(Base::Int),
                V::Float(_) => Union::atom(Base::Float),
                V::ShortText(_) => Union::atom(Base::Str),
                V::Scalar(v) => Union::atom(v.kind()),
                V::Bit(_) => Union::atom(Base::Bool),
                _ => Union::NEVER,
            })
        })?;
        Ok(V::Width(bound, selected))
    }
}

impl Width {
    fn incoming(&self, up: &[V]) -> Option<Base> {
        match up.get(self.slot) {
            Some(V::Width(_, w)) => *w,
            _ => None,
        }
    }

    #[inline]
    pub(super) fn choose<E>(
        &self,
        p: &Program,
        incoming: Option<Base>,
        mut input: impl FnMut(Src) -> Result<Union, E>,
    ) -> Result<(Union, Option<Base>), E> {
        let mut bound = self.lower;
        if let Some(tag) = incoming {
            bound = bound.lub(Union::atom(tag));
        }
        for &x in self.inputs.slice(p) {
            bound = bound.lub(input(x)?);
        }
        let selected = bound.sole_atom().filter(|b| {
            (self.shared || incoming.is_some()) && matches!(b, Base::Rat | Base::Float)
        });
        // A later demand can depend on this division's result. It is
        // at least rational even when both inputs are integral.
        Ok((bound.lub(Union::atom(Base::Rat)), selected))
    }
}
