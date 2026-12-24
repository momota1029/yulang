//! Recover names for an unannotated result that forwards a higher
//! application. Only an identical, isolated input port is evidence.
//! A union, a conversion or an unconstrained output keeps its own view.
use super::*;

impl Header {
    pub(in super::super::super) fn public(mut self, d: &Driver<'_>, ty: &Ty) -> Arc<Self> {
        if self.result.is_none()
            && !d.attached.kinds.enum_fields.is_empty()
            && let Some(result) = self.forwarded(ty)
        {
            self.show[self.inputs.len()] = Some(result.text(d));
        }
        Arc::new(self)
    }

    fn forwarded(&self, mut ty: &Ty) -> Option<Term> {
        let mut names = HashMap::new();
        let mut higher = false;
        for written in &self.inputs {
            let Ty::Arrow(arg, _, rest) = ty else {
                return None;
            };
            ty = rest;
            let Some(term) = written else { continue };
            match arg.as_ref() {
                Ty::Input(i, _) => {
                    names.insert(*i, term.clone());
                }
                Ty::Enum(head, product) => {
                    let Ty::Product(items, layout) = product.as_ref() else {
                        continue;
                    };
                    let Some(p) = &layout.enum_parameters else {
                        continue;
                    };
                    if !matches!((&term.head, head.owner), (H::Known(C::Enum(a)), Nominal::MultiEnum(b)) if *a==b)
                    {
                        continue;
                    }
                    higher = true;
                    let binding = p
                        .slots
                        .iter()
                        .map(|(k, &i)| Some((k.clone(), term.args.get(i)?.clone())))
                        .collect::<Option<_>>()?;
                    for (i, app) in p.fields.iter().enumerate() {
                        if let Some(Ty::Input(id, _)) = items.get(&Field::Index(p.slots.len() + i))
                        {
                            let label = app.subst(&binding);
                            if let Some(old) = names.insert(*id, label.clone())
                                && old != label
                            {
                                return None;
                            }
                        }
                    }
                }
                _ => (),
            }
        }
        let single = |t: &Ty| {
            let Ty::Output(ids, Bound::NEVER) = t else {
                return None;
            };
            let [id] = ids.as_slice() else { return None };
            names.get(id)
        };
        if higher && let Some(label) = single(ty) {
            return Some(label.clone());
        }
        let Ty::Enum(head, fields) = ty else {
            return None;
        };
        let Nominal::MultiEnum(owner) = head.owner else {
            return None;
        };
        let Ty::Product(items, layout) = fields.as_ref() else {
            return None;
        };
        let params = layout.enum_parameters.as_ref()?;
        let mut vars = HashMap::new();
        for (i, field) in params.fields.iter().enumerate() {
            let actual = single(items.get(&Field::Index(params.slots.len() + i))?)?;
            if !field.constrain(actual, &mut vars) {
                return None;
            }
        }
        let mut args = vec![Term::hole(); params.slots.len()];
        for (k, &i) in &params.slots {
            args[i] = vars.remove(k)?;
        }
        Some(Term::of(C::Enum(owner), args))
    }
}
