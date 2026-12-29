//! §6.1. No implementation is in scope when the public method type
//! is inferred. Keep the same receiver for calls on either operand.
use super::*;

impl Driver<'_> {
    pub(in super::super::super::super) fn default_contract(
        &self,
        role: &attached::Signature,
        receiver: &str,
        argument: Option<&str>,
        expr: &Node,
    ) -> Check<attached::Contract> {
        let mut g = Graph::with_casts(self, expr);
        let now = g.row();
        let this = g.port();
        let mut params = HashMap::from([(receiver.to_owned(), this)]);
        let arg = argument.map(|name| {
            let port = g.port();
            if name != "_" {
                params.insert(name.to_owned(), port);
            }
            port
        });
        let mut dots = Vec::new();
        let locals = HashMap::new();
        let mut schedule = Schedule::default();
        let mut source = Source {
            marker: None,
            d: self,
            position: None,
            params: &params,
            locals: &locals,
            g: &mut g,
            dots: &mut dots,
            in_arm: false,
            owner: 0,
            schedule: &mut schedule,
        };
        let Some(out) = source.expr(expr, now) else {
            return Err(schedule
                .invalid
                .or(schedule.missing)
                .unwrap_or_else(|| unsupported(expr)));
        };
        g.settle(out);
        let valid = handler::resolve(self, &locals, &mut g, dots, &mut schedule);
        if let Some(e) = schedule.invalid.or(schedule.missing) {
            return Err(e);
        }
        if valid != Some(true)
            || g.selection_error.is_some()
            || !g.positions.is_empty()
            || !g.unconstrained(this)
        {
            return Err(inconsistent(self, &g, expr));
        }
        let mut contract = attached::Contract {
            fixed: g.visible(now).to_vec(),
            ..Default::default()
        };
        for (value, selector, _) in &g.elements {
            let selector = selector.as_ref().ok_or_else(|| unsupported(expr))?;
            let demand = selector.unary().ok_or_else(|| unsupported(expr))?;
            if !g.supplies(this, *value)
                || !(demand.id == role.id
                    || self
                        .attached
                        .inherited(&role.name)
                        .any(|sig| sig.id == demand.id))
            {
                return Err(mismatch(expr));
            }
            if let Some(arg) = arg {
                contract.receiver_input |= g.supplies(arg, *value);
            }
            for &(i, origin) in &selector.rows {
                if g.exposes_row(origin, now) {
                    if demand.id != role.id {
                        return Err(unsupported(expr));
                    }
                    if !contract.slots.contains(&i) {
                        contract.slots.push(i);
                    }
                }
            }
        }
        if let Some(arg) = arg {
            if contract.receiver_input {
                if !g.unconstrained(arg) {
                    return Err(mismatch(expr));
                }
            } else {
                let base = g.scalar_demand(arg).ok_or_else(|| unsupported(expr))?;
                contract.ordinary = Some(Rc::new(effects::MethodArgument::scalar(base)));
            }
        }
        if g.supplies(this, out)
            || (contract.receiver_input && arg.is_some_and(|v| g.supplies(v, out)))
        {
            // A concrete alternative at this join cannot be the result
            // type for *every* future choice of the receiver.
            if !g.unconstrained(out) {
                return Err(mismatch(expr));
            }
            contract.receiver_result = true;
        } else {
            let bound = g.receiver_bound(out);
            contract.value = Some(
                bound
                    .scalars
                    .sole_atom()
                    .filter(|&b| bound == Bound::scalar(b))
                    .ok_or_else(|| unsupported(expr))?,
            );
        }
        Ok(contract)
    }
}
