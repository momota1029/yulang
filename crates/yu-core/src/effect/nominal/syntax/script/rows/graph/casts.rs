//! §6.5. A conversion checks a source and produces a distinct result.
//! Only expected types introduce these boundaries, never ordinary flow.
use super::*;

#[derive(Clone)]
pub(super) struct Boundaries {
    rules: Rc<Casts>,
    calls: HashMap<Id, Output>,
}

#[derive(Clone)]
enum Output {
    Waiting(Vec<Id>),
    Known(Id),
}

impl Graph {
    pub(in super::super) fn with_casts(d: &Driver<'_>) -> Self {
        Self {
            casts: (!d.casts.is_empty()).then(|| {
                Box::new(Boundaries {
                    rules: d.casts.clone(),
                    calls: HashMap::new(),
                })
            }),
            ..Self::default()
        }
    }

    // A delayed C call has a fresh result port until the optional
    // argument plan is fixed. Its consumers can be read on either side
    // of that decision. Only the producer, never a consumer's demand,
    // supplies the source of a conversion.
    pub(in super::super) fn defer_call(&mut self, call: defaults::Pending) {
        if let Some(casts) = &mut self.casts {
            casts.calls.insert(call.result, Output::Waiting(Vec::new()));
        }
        self.pending_calls.push(call);
    }

    pub(in super::super) fn connect_result(&mut self, out: Id, result: Id) {
        self.flow(out, result);
        if let Some(casts) = &mut self.casts
            && let Some(Output::Waiting(targets)) = casts.calls.insert(result, Output::Known(out))
        {
            for target in targets {
                let checked = self.expected(out, target);
                self.flow(checked, target);
            }
        }
    }

    fn ground_name(&self, id: Id, input: bool) -> Option<&str> {
        if let Some((head, _)) = self.variants.get(&id) {
            return (head.layout.as_ref()?.arity == 0).then_some(&head.name);
        }
        // An opened input contributes only its upper bound. Reading a
        // previous argument's lower bound here would pick a cast by order.
        let b = if input {
            self.ports[id].upper?
        } else {
            self.receiver_bound(id)
        };
        let atom = b.scalars.sole_atom()?;
        (b == Bound::scalar(atom)).then_some(atom.name())
    }

    pub(in super::super) fn expected(&mut self, value: Id, target: Id) -> Id {
        if self.casts.is_none() || self.ground_name(target, true).is_none() {
            return value;
        }
        let mut source = value;
        let casts = self.casts.as_mut().unwrap();
        while let Some(output) = casts.calls.get_mut(&source) {
            match output {
                Output::Waiting(targets) => {
                    targets.push(target);
                    return target;
                }
                Output::Known(id) => source = *id,
            }
        }
        if let (Some(b), Some(a)) = (
            self.ground_name(target, true),
            self.ground_name(source, false),
        ) && a != b
            && !Base::from_name(a)
                .zip(Base::from_name(b))
                .is_some_and(|(x, y)| x.below(y))
            && self
                .casts
                .as_ref()
                .unwrap()
                .rules
                .contains_key(&(a.into(), b.into()))
        {
            if let Some(atom) = Base::from_name(a) {
                self.require(value, Bound::scalar(atom));
            } else {
                let head = self.variants[&source].0.clone();
                let args = self.port();
                self.product(args, Product::new(), false);
                let domain = self.variant(head, args, false);
                self.flow(value, domain);
            }
            return target;
        }
        value
    }
}
