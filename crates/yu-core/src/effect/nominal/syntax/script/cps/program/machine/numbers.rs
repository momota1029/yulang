use super::*;

impl Program {
    // CheckedFloat.convert. Only a scalar target or a resolved floor at
    // this use forces an integer to float. A dynamic width may select a
    // different dictionary on the next activation of the same function.
    pub(super) fn requires_float(&self, op: Instr) -> bool {
        match op {
            Instr::Cast(_, _, id) => matches!(
                self.conversions.get(id as usize),
                Some(Shape::Number(Base::Float))
            ),
            Instr::Widen(_, _, Src::Minimum(Base::Float), _) => true,
            _ => false,
        }
    }
}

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
            V::Closure(id, f) => f
                .captures
                .get(self.p.functions[*id as usize].lexical..)
                .ok_or(Invalid)?,
            _ => &[],
        };
        let (bound, selected) = rule.choose::<RuntimeError>(self.p, rule.incoming(up), |x| {
            Ok(match self.read(x)? {
                V::Width(quotient, _) => quotient,
                V::Small(_) => Union::atom(Base::Int),
                V::Float(_) => Union::atom(Base::Float),
                V::ShortText(_) | V::Joined(_) => Union::atom(Base::Str),
                V::Scalar(v) => Union::atom(v.kind()),
                V::Bit(_) => Union::atom(Base::Bool),
                _ => Union::NEVER,
            })
        })?;
        Ok(V::Width(bound, selected))
    }
}

impl V {
    // RegisterCalls.local_width_slots. Replace only the dictionary
    // suffix in a private copy. Never unwrap a guard or reapply an arg.
    pub(super) fn select_widths(&mut self, p: &Program, widths: SmallVec<[V; 2]>) -> Run<()> {
        let mut target = self;
        loop {
            match target {
                V::Crossed(pair, _) => target = &mut Rc::make_mut(pair).1,
                V::Partial(part) => target = &mut Rc::make_mut(part).callee,
                V::Function(id) => {
                    *target = V::Closure(
                        *id,
                        Rc::new(value::Closure {
                            owners: Box::default(),
                            captures: widths,
                            guard: None,
                        }),
                    );
                    return Ok(());
                }
                V::Closure(id, closure) => {
                    let cells = &mut Rc::make_mut(closure).captures;
                    cells.truncate(p.functions[*id as usize].lexical);
                    cells.extend(widths);
                    return Ok(());
                }
                _ => return Err(Invalid),
            }
        }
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
