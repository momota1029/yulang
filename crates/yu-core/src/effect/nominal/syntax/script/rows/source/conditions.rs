//! §3.6. Each guard precedes its body. A missing else wraps the joined result once.
use super::*;

impl Source<'_, '_> {
    // A later use can place this expression in a condition. Record
    // evaluation order before generalization drops duplicate row atoms.
    pub(super) fn ordered(
        &mut self,
        now: Id,
        part: impl FnOnce(&mut Self, Id) -> Option<Id>,
    ) -> Option<Id> {
        let (v, row) = self.computation(part)?;
        if let Some(r) = row {
            self.g
                .stage(now, r, self.d.junction.as_ref().map(|f| f.offers));
        }
        Some(v)
    }

    // Only the selected body runs. Allocate the common join lazily,
    // keeping a pure decision free of incoming row edges.
    pub(super) fn branch(&mut self, body: &Node, now: Id, join: &mut Option<Id>) -> Option<Id> {
        self.branch_value(body, now, join, false)
            .map(|(value, _)| value)
    }

    pub(super) fn branch_value(
        &mut self,
        body: &Node,
        now: Id,
        join: &mut Option<Id>,
        completion: bool,
    ) -> Option<(Id, Option<Key>)> {
        let mut exit = None;
        let (value, row) = self.computation(|s, r| {
            if completion {
                let (value, key) = s.completed_expression(body, r)?;
                exit = key;
                Some(value)
            } else {
                s.expr(body, r)
            }
        })?;
        if let Some(row) = row {
            let target = *join.get_or_insert_with(|| self.g.choice(now));
            self.g.include(row, target);
        }
        Some((value, exit))
    }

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
                self.g.close_condition(row, family, now);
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

    pub(super) fn test_expression(&mut self, now: Id, test: &Node) -> Option<()> {
        self.condition(now, |s, r| {
            let id = s.expr(test, r)?;
            s.g.demand_site(
                s.d,
                id,
                Bound::scalar(Base::Bool),
                test,
                OriginKind::Requirement,
            );
            Some(id)
        })
    }

    pub(super) fn conditional(&mut self, n: &Node, now: Id) -> Option<Id> {
        let mut join = None;
        let mut known_tests = self.g.source_closures_enabled();
        let mut callable = None;
        let (values, fallback) = control::branches(n, |test, body| {
            if known_tests {
                known_tests = Self::known_boolean_test(test.clone());
            }
            self.test_expression(now, &test)
                .ok_or_else(|| unsupported(&test))?;
            let value = self
                .branch_value(&body, now, &mut join, true)
                .ok_or_else(|| unsupported(&body))?;
            if callable.is_none() && known_tests {
                callable = self.g.source_closure(&body);
            }
            Ok(value)
        })
        .ok()?;
        let mut values = values.rev();
        let (mut result, mut exit) = match &fallback {
            Some(other) => self.branch_value(other, now, &mut join, true)?,
            None => (values.next()?.0, None),
        };
        for (v, arm_exit) in values {
            result = self.g.join_branch_values(v, result);
            if exit != arm_exit {
                exit = None;
            }
            #[cfg(test)]
            events::join(self.g);
        }
        if let Some(other) = &fallback {
            if self.d.may_use_any {
                self.g.list_constructions.push((n.clone(), result));
            }
            if known_tests {
                if let Some(producer) = callable.or_else(|| self.g.source_closure(other)) {
                    self.g.record_source_closure(n, &producer);
                }
            }
        } else {
            let [just, _] = self.d.lib.option_tags()?;
            let owner = just.owner;
            let head = Head {
                owner: Nominal::Enum(owner),
                layout: None,
                name: self.d.types.enum_name(owner).into(),
            };
            result = self.g.variant(head, result, true);
        }
        // Only exhaustive arms with the same resolved key prove completion.
        self.note_strict_exit(result, n, exit);
        Some(result)
    }
}
