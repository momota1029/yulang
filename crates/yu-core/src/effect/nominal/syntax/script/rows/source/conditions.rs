//! §3.6. Each guard precedes its body. A missing else wraps the joined result once.
use super::*;

impl Source<'_, '_> {
    pub(super) fn conditional(&mut self, n: &Node, now: Id) -> Option<Id> {
        let (values, fallback) = control::branches(n, |test, body| {
            let bit = self.expr(&test, now).ok_or_else(|| unsupported(&test))?;
            self.g.require(bit, Bound::scalar(Base::Bool));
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
                owner,
                name: self.d.types.enum_name(owner).into(),
            };
            result = self.g.variant(head, result, true);
        }
        Some(result)
    }
}
