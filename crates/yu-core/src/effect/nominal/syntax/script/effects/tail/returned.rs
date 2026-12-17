//! ScriptEscape.CapturedCall. A returned lambda may call a function
//! saved by an earlier installation. Its environment is data, so one
//! dispatch site works for every depth of the captured chain.
use super::*;

impl Driver<'_> {
    pub(in super::super) fn call_returned(
        &mut self,
        from: usize,
        scope: apply::CallScope<'_>,
        arg: Data,
        site: &Node,
    ) -> Check<Data> {
        let root = self.effects.origin(from);
        let unit = matches!(&arg, Data::Tuple(t) if t.is_empty());
        if !unit
            && !matches!(
                arg,
                Data::Scalar(..) | Data::Inferred(..) | Data::Sequence(_) | Data::Pending(_)
            )
        {
            return self.dispatch(from, site, |d, v| d.supply_in(scope, v, arg.clone(), site));
        }
        // Once the strict argument is evaluated, different call sites
        // can use the same table. Never expand all paths through them.
        if let Some(index) = self.effects.tails.iter().rposition(
            |frame| matches!(frame.target, Target::Returned { root: r, .. } if r == root),
        ) {
            let frame = &self.effects.tails[index];
            if !matches!(frame.target, Target::Returned {unit: u, ..} if u == unit) {
                return Err(mismatch(site));
            }
            if !self
                .effects
                .same_visibility(&frame.initial.visible, &scope.body.visible)
                || frame.active != self.effects.active
            {
                return Err(unsupported(site));
            }
            let first = frame.first;
            let mut params = Vec::with_capacity(2);
            params.push((Data::Closure(from), first));
            if !unit {
                params.push((arg, first + 1));
            }
            return self.invoke_recursive(index, scope.body, params, site);
        }

        let first = self.copy_closure(from, site)?;
        self.steps.push(Step::Set { to: first, from });
        // Both operands have private positions. Re-entry reads both
        // sources from the frozen caller, even if the slots overlap.
        let arg = match arg {
            Data::Scalar(_, e) | Data::Inferred(e, _) => self.inferred(e),
            _ => self.snapshot(&arg, site)?,
        };
        let mut local = scope.body.clone();
        let entry = self.steps.len() + 1;
        local.visible.push(entry - 1);
        self.steps.push(Step::Jump(entry));
        self.effects.tails.push(Loop {
            target: Target::Returned { root, unit },
            first,
            entry,
            start: self.effects.sends.len(),
            returns: Vec::new(),
            product_result: None,
            depth: self.depth,
            active: self.effects.active.clone(),
            initial: Env {
                visible: local.visible.clone(),
                ..Env::default()
            },
            transferable: true,
            table: None,
            params: Vec::new(),
            callback_swap: None,
            fresh_callback: None,
            products: Vec::new(),
        });
        let inner = apply::CallScope {
            body: &local,
            ..scope
        };
        let result = self.dispatch(first, site, |d, v| d.supply_in(inner, v, arg.clone(), site));
        self.end_loop(result, site)
    }
}
