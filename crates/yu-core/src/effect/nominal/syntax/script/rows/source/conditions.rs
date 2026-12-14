//! §3.6. Each guard precedes its body. A missing else wraps the joined result once.
use super::*;

impl Source<'_, '_> {
    // §5.9. Only a test is inside this delimiter. Use the ordinary
    // signed residual so that protection survives specialization.
    pub(super) fn condition(
        &mut self,
        now: Id,
        test: impl FnOnce(&mut Self, Id) -> Option<Id>,
    ) -> Option<()> {
        let value = if let Some(family) = &self.d.junction {
            let (value, row) = self.computation(test)?;
            if let Some(row) = row {
                self.g.residual(row, family.keys.to_vec(), now);
            }
            value
        } else {
            test(self, now)?
        };
        self.g.require(value, Bound::scalar(Base::Bool));
        #[cfg(test)]
        self.g.guards.push(value);
        Some(())
    }

    pub(super) fn conditional(&mut self, n: &Node, now: Id) -> Option<Id> {
        let (values, fallback) = control::branches(n, |test, body| {
            self.condition(now, |s, r| s.expr(&test, r))
                .ok_or_else(|| unsupported(&test))?;
            self.expr(&body, now).ok_or_else(|| unsupported(&body))
        })
        .ok()?;
        let mut values = values.rev();
        let mut result = match &fallback {
            Some(other) => self.expr(other, now)?,
            None => values.next()?,
        };
        for v in values {
            result = self.g.join_values(v, result);
        }
        if fallback.is_none() {
            let [just, _] = self.d.lib.option_tags()?;
            let owner = just.owner;
            let head = Head {
                owner: Nominal::Enum(owner),
                name: self.d.types.enum_name(owner).into(),
            };
            result = self.g.variant(head, result, true);
        }
        Some(result)
    }
}
