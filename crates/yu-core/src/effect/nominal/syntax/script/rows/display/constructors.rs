//! Public parameters of a higher enum are recovered from the saturated
//! occurrences. A missing alternative supplies no evidence. These are
//! projections for printing, never additional constraints.
use super::*;

enum Argument<'a> {
    Full(&'a Ty),
    Prefix(&'a str, Vec<Argument<'a>>),
    Missing,
}

fn parameters<'a>(items: &'a Product<Ty>, params: &kinds::Parameters) -> Vec<Argument<'a>> {
    let n = params.slots.len();
    let mut args = (0..n).map(|_| Argument::Missing).collect::<Vec<_>>();
    for (i, field) in params.fields.iter().enumerate() {
        if let Some(value) = items.get(&Field::Index(n + i)) {
            observe(params, &mut args, field, Argument::Full(value));
        }
    }
    for (i, arg) in args.iter_mut().enumerate() {
        if matches!(arg, Argument::Missing)
            && let Some(item) = items.get(&Field::Index(i))
        {
            *arg = Argument::Full(item);
        }
    }
    args
}

fn observe<'a>(
    params: &kinds::Parameters,
    out: &mut [Argument<'a>],
    pattern: &kinds::Term,
    value: Argument<'a>,
) {
    let slot = match &pattern.head {
        kinds::Head::Param(key) => params.slots.get(key).copied(),
        _ => None,
    };
    if pattern.args.is_empty() {
        if let Some(i) = slot
            && matches!(out[i], Argument::Missing)
            && !matches!(value, Argument::Full(Ty::Output(xs, b)) if xs.is_empty() && *b == Bound::NEVER)
        {
            out[i] = value;
        }
        return;
    }
    let (head, mut actual) = match value {
        Argument::Prefix(name, args) => (name, args),
        Argument::Full(Ty::List(_, item, ..)) => ("list", vec![Argument::Full(item)]),
        Argument::Full(Ty::Enum(h, arg)) => {
            let fields = if let Ty::Product(fields, layout) = arg.as_ref()
                && !matches!(h.owner, Nominal::Enum(_))
            {
                if let Some(params) = &layout.enum_parameters {
                    parameters(fields, params)
                } else {
                    let n = h.layout.as_ref().map_or(fields.len(), |l| l.arity);
                    fields.values().take(n).map(Argument::Full).collect()
                }
            } else {
                vec![Argument::Full(arg)]
            };
            (h.name.as_ref(), fields)
        }
        Argument::Full(Ty::Product(fields, _)) if product::tuple(fields) => {
            ("", fields.values().map(Argument::Full).collect())
        }
        _ => return,
    };
    let Some(n) = actual.len().checked_sub(pattern.args.len()) else {
        return;
    };
    for (pattern, item) in pattern.args.iter().zip(actual.drain(n..)) {
        observe(params, out, pattern, item);
    }
    if let Some(i) = slot
        && !head.is_empty()
    {
        out[i] = Argument::Prefix(head, actual);
    }
}

impl Names {
    fn show_application(&mut self, name: &str, args: Vec<Argument<'_>>) -> String {
        let mut result = name.to_owned();
        for arg in args {
            result.push(' ');
            let (text, group) = match arg {
                Argument::Prefix(head, values) => {
                    let group = !values.is_empty();
                    (self.show_application(head, values), group)
                }
                Argument::Full(t) => (
                    self.ty(t),
                    matches!(
                        t,
                        Ty::Enum(..) | Ty::Arrow(..) | Ty::List(..) | Ty::Packed(..)
                    ),
                ),
                Argument::Missing => ("_".into(), false),
            };
            if group {
                result.push('(');
            }
            result.push_str(&text);
            if group {
                result.push(')');
            }
        }
        result
    }

    pub(super) fn applied_enum(
        &mut self,
        name: &str,
        items: &Product<Ty>,
        params: &kinds::Parameters,
    ) -> String {
        self.show_application(name, parameters(items, params))
    }
}
